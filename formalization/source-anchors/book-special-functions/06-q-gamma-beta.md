# #h-171615cfc51ffbf3 q-Gamma 实值构造与 Jackson Beta 恒等式

固定 $0<q<1$。对实数 $s>0$，定义
$$
P_q(s)=\prod_{j=0}^\infty(1-q^{s+j}),\quad
\Gamma_q(s)=(1-q)^{1-s}P_q(1)/P_q(s),\quad
[s]_q=(1-q^s)/(1-q).
$$

定理 #h-ed251461d8e901ff（q-Gamma 乘积的收敛、正性和移位）：$P_q(s)$ 是实际收敛且严格正的无限乘积，满足 $P_q(s)=(1-q^s)P_q(s+1)$；因而 $\Gamma_q(s)>0$。

证明：每一因子严格正。几何级数 $\sum_j q^s q^j$ 有限，标准绝对尾扰动定理给乘积收敛，且 $\sum_j\log(1-q^{s+j})$ 收敛。由实对数与指数的标准无限积定理，$P_q(s)$ 等于该对数和的指数，严格正。拆出第零项并重排余项即得移位。反复使用移位得到 $P_q(s)=(q^s;q)_nP_q(s+n)$。

定理 #h-fb064056ec323340（q-Gamma 的归一化与递推）：$\Gamma_q(1)=1$，对每个 $s>0$，$\Gamma_q(s+1)=[s]_q\Gamma_q(s)$。特别，对整数 $n\ge1$，
$$
\Gamma_q(n)=\prod_{j=1}^{n-1}[j]_q.
$$
证明：由 @h-ed251461d8e901ff 正性，所有分母可约去；代入余项移位等式直接得到归一化和递推，整数情形由有限归纳得到。

定理 #h-4adb6cb4aa27a3eb（Jackson Beta 与 q-Gamma）：对任意实 $x,y>0$，Jackson 积分给出的级数
$$
B_q(x,y)=(1-q)\sum_{k=0}^\infty
q^k(q^k)^{x-1}\frac{P_q(k+1)}{P_q(k+y)}
$$
项非负且可求和，并满足
$$
B_q(x,y)=\frac{\Gamma_q(x)\Gamma_q(y)}{\Gamma_q(x+y)}
=B_q(y,x).
$$

证明：几何节点处的实阶 q-Pochhammer 比值就是 $P_q(k+1)/P_q(k+y)$，$q^k(q^k)^{x-1}=(q^x)^k$。由 @h-ed251461d8e901ff 的有限移位，
$$
\frac{P_q(k+1)}{P_q(k+y)}
=\frac{P_q(1)}{P_q(y)}\frac{(q^y;q)_k}{(q;q)_k}.
$$
由于 $0<q^x<1$，已证明的一般无限 q-二项式定理可安全使用，故原和可求和（其项由正乘积及正实幂的乘积而非负），且总和为
$$
(1-q)\frac{P_q(1)P_q(x+y)}{P_q(x)P_q(y)}.
$$
代入 $\Gamma_q$ 定义，实幂指数相加并约去严格正的分母，得到比值公式。交换 $x,y$ 即得对称性。

来源：《特殊函数》第七十七章 77.1 的实值乘积构造、严格正性、归一化和递推；77.4 的 Jackson Beta 有限性、比值公式及对称性。这一批未验证严格对数凸性、二阶导数、一般 Jackson 积分理论、q 趋一极限或整章。
