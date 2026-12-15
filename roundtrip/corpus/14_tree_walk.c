/* Copyright (C) 2026 Jonas Claeson
 * SPDX-License-Identifier: AGPL-3.0-or-later */
/* Pattern: recursive tree walk over a global array-based binary tree (index links) */
#include <stdint.h>

#define NIL 0xFF
#define NODES 16

typedef struct {
    int16_t key;
    uint8_t left;
    uint8_t right;
} node_t;

node_t tree[NODES] = {
    {50, 1, 2}, {30, 3, 4}, {70, 5, 6}, {20, 7, NIL}, {40, NIL, 8},
    {60, NIL, NIL}, {80, 9, 10}, {10, NIL, NIL}, {45, NIL, NIL}, {75, NIL, NIL},
    {90, NIL, NIL}, {0, NIL, NIL}, {0, NIL, NIL}, {0, NIL, NIL}, {0, NIL, NIL}, {0, NIL, NIL}
};
uint8_t node_used = 11;
uint8_t visit_order[NODES];
uint8_t visit_n;

static int32_t sum_r(uint8_t n, uint32_t depth)
{
    if (n >= NODES || depth > 20)
        return 0;
    return tree[n].key + sum_r(tree[n].left, depth + 1) + sum_r(tree[n].right, depth + 1);
}

static uint32_t height_r(uint8_t n, uint32_t depth)
{
    uint32_t l, r;
    if (n >= NODES || depth > 20)
        return 0;
    l = height_r(tree[n].left, depth + 1);
    r = height_r(tree[n].right, depth + 1);
    return 1 + (l > r ? l : r);
}

static void inorder_r(uint8_t n, uint32_t depth)
{
    if (n >= NODES || depth > 20)
        return;
    inorder_r(tree[n].left, depth + 1);
    if (visit_n < NODES)
        visit_order[visit_n++] = n;
    inorder_r(tree[n].right, depth + 1);
}

int32_t t_sum(void)
{
    return sum_r(0, 0);
}

uint32_t t_height_inorder(void)
{
    visit_n = 0;
    inorder_r(0, 0);
    return height_r(0, 0) * 100u + visit_n;
}

int32_t t_insert(int16_t key)
{
    uint8_t cur = 0;
    uint32_t steps = 0;
    if (node_used >= NODES)
        return -1;
    while (steps < 20) {
        uint8_t *link;
        steps++;
        if (key == tree[cur].key)
            return -2;
        link = key < tree[cur].key ? &tree[cur].left : &tree[cur].right;
        if (*link == NIL) {
            tree[node_used].key = key;
            tree[node_used].left = NIL;
            tree[node_used].right = NIL;
            *link = node_used;
            node_used++;
            return (int32_t)steps;
        }
        cur = *link;
        if (cur >= NODES)
            return -3;
    }
    return -4;
}
