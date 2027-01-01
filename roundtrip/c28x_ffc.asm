; Copyright (C) 2026 Jonas Claeson
; SPDX-License-Identifier: AGPL-3.0-or-later
;
; Division helpers called with FFC (run_c28x.py --ffc), as code of TI's older
; ABI calls its own: the return address is in XAR7 and not on the stack, and
; every other register they do not use is the caller's still.

        .text

; ACC / the divisor at *-SP[2], in ACC
        .global ffc_divl
ffc_divl:
        CLRC    OVM
        CLRC    TC
        ABSTC   ACC                     ; TC: the dividend's sign
        MOVL    P,ACC
        MOVL    ACC,*-SP[2]
        ABSTC   ACC                     ; TC: the quotient's sign
        MOVL    *-SP[2],ACC
        MOVB    ACC,#0
        RPT     #31
     || SUBCUL  ACC,*-SP[2]             ; P: the quotient, ACC: the remainder
        MOVL    ACC,P
        NEGTC   ACC
        LB      *XAR7

; ACC % the divisor at *-SP[2], in ACC
        .global ffc_modl
ffc_modl:
        CLRC    OVM
        CLRC    TC
        ABSTC   ACC
        MOVL    P,ACC
        MOVL    ACC,*-SP[2]
        ABS     ACC
        MOVL    *-SP[2],ACC
        MOVB    ACC,#0
        RPT     #31
     || SUBCUL  ACC,*-SP[2]
        NEGTC   ACC
        LB      *XAR7

; AL % AH, in AL: with a stack slot of its own
        .global ffc_modu
ffc_modu:
        MOV     *SP++,AH
        MOVU    ACC,AL
        RPT     #15
     || SUBCU   ACC,*-SP[1]             ; AL: the quotient, AH: the remainder
        MOV     AL,AH
        SUBB    SP,#1
        LB      *XAR7
