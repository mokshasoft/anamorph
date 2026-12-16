/* Where things are on an F2806x: code and constants in flash, variables in RAM */
MEMORY
{
  PAGE 0: FLASH (RX) : origin = 0x3d8000, length = 0x1ff80
  PAGE 1: STACK (RW) : origin = 0x000400, length = 0x400
          RAM   (RW) : origin = 0x008000, length = 0xc000
}
SECTIONS
{
  .text   : > FLASH PAGE 0
  .const  : > FLASH PAGE 0
  .switch : > FLASH PAGE 0
  .stack  : > STACK PAGE 1
  .bss    : > RAM PAGE 1
  .data   : > RAM PAGE 1
}
