# #h-d164dd78cf73093b 球面环路余乘法的代数证据

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的《Morse 理论》`47_loop_sphere_pontryagin_and_divided_power_cohomology.md`。本页的稳定标识用于核对以下代数命题。教材原有公式和题解的原文位置及 SHA-256 另见本目录的来源索引。余乘法的拓扑构造、同调环的识别与杯积的对角配对仍是教材给出的输入。

定理 #h-0c8617e3029274f7（反交换元的幂展开）：若 $A,B$ 属于有单位环且 $BA=-AB$，则每个 $k\ge0$ 都满足

$$
\begin{aligned}
(A+B)^{2k}
 &=\sum_{i=0}^k\binom{k}{i}A^{2i}B^{2(k-i)},\\
(A+B)^{2k+1}
 &=\sum_{i=0}^k\binom{k}{i}
   \bigl(A^{2i+1}B^{2(k-i)}+A^{2i}B^{2(k-i)+1}\bigr).
\end{aligned}
$$

证明。反交换关系给出 $(A+B)^2=A^2+B^2$，且每个元的平方与另一元交换。对这两个平方使用 Mathlib 的交换元二项式定理。奇数次再右乘 $A+B$，用 $B$ 的偶次幂与 $A$ 交换。

命题 #h-ec4e45fc4a9688d2（带符号张量的系数模型）：在 $\mathbb Z[X,Y]$ 上取

$$
A=\begin{pmatrix}X&0\\0&\epsilon X\end{pmatrix},\qquad
B=\begin{pmatrix}0&Y\\Y&0\end{pmatrix},\qquad
\epsilon\in\{1,-1\}.
$$

则 $BA=\epsilon AB$。令 $C_{i,j}(M)$ 为矩阵 $M$ 第一行两项之和中的 $X^iY^j$ 系数，则 $C_{i,j}\colon M_2(\mathbb Z[X,Y])\to\mathbb Z$ 可加，并且

$$
C_{i,j}(A^rB^s)=
\begin{cases}
1,&i=r,\ j=s,\\
0,&\text{其余情形}.
\end{cases}
$$

证明。$A^r$ 的第一行为 $(X^r,0)$；右乘 $B$ 会把任一行的和乘以 $Y$，所以 $B^s$ 的第一行之和为 $Y^s$。因此 $A^rB^s$ 的第一行之和恰为 $X^rY^s$。

命题 #h-0b6a90ebe551636d（余乘法幂的整数系数）：在上述模型中，$\epsilon=1$ 时 $C_{2,2}((A+B)^4)=6$；$\epsilon=-1$ 时 $C_{3,2}((A+B)^5)=2$，并且对任意 $i,j,k\ge0$ 有

$$
C_{2i+1,2j+1}((A+B)^{2k})=0.
$$

证明。把对应的整数系数函数施加到交换或反交换的幂展开上。前两个系数分别为 $\binom42$ 和 $\binom21$；偶数次展开每一项的两个指数均为偶数。

