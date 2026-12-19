/* Written from the record (bugs/ti-cl2000/widened-unsigned-compared-signed),
 * not run. On the C28x, unsigned int has 16 bits and long 32. */
int f(unsigned int x)
{
    return (long)x > 5;   /* f(0x8000) == 1 */
}
