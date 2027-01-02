# 第三十一章　消失 Carleson 条件、紧性与本质范数

Carleson 嵌入定理给出了 Hardy 空间到盘内测度的平方可积空间之间的有界嵌入判据，但有界性不能保证紧性。若某列单位向量在趋于边界的局部区域集中，其像的范数仍有统一正下界，则可能产生紧性障碍。本章通过将测度分解为内圆盘部分与边界尾部，证明紧性等价于小盒质量与弧长之比**一致趋零**。

## 31.1 消失 Carleson 测度的紧嵌入判据

设 $\mu$ 是[上一章](30_hardy_carleson_embedding_and_kernel_testing.md)的有限 Carleson 测度，$J_\mu:H^2\to L^2(\mu)$ 是自然嵌入。令
$$
 b_\mu(h)=\sup_{0<m(I)\le h}\frac{\mu(S(I))}{m(I)},\qquad
 \Lambda(\mu)=\lim_{h\downarrow0}b_\mu(h).
 \tag{31.1}
$$
由于 $b_\mu$ 随 $h$ 单调不减且以 $[\mu]_{\mathrm C}$ 为上界，上述极限存在且有限。若 $\Lambda(\mu)=0$，称为**消失 Carleson 测度**。此极限要求对所有可能的弧心一致成立，而不仅是在固定弧心处成立。

**定理 31.1（紧嵌入判据）。** 下列三项等价：
1. $J_\mu$ 是紧算子。
2. $\Lambda(\mu)=0$。
3. 当 $|a|\uparrow1$ 时，$\|J_\mu k_a\|_{L^2(\mu)}\to0$，不限制 $a$ 的角方向。

**证明。** 归一化核在 $|a|\uparrow1$ 时弱趋于零：对每个多项式 $p$，
$$
 |\langle p,k_a\rangle|
   =\sqrt{1-|a|^2}\,|p(a)|\longrightarrow0,
$$
归一化核的范数恒为一，故由多项式的稠密性，上述极限对任意 $H^2$ 函数成立。紧算子将有界弱零族映为范数趋零的族：否则存在一列像的范数具有正下界，由紧性可取范数收敛子列，其弱极限必为零，矛盾。由此得第一项蕴含第三项。若第二项不成立，则存在长度 $\ell_j\downarrow0$ 的一列弧 $I_j$，使盒比具有一致正下界；取 $a_j=(1-\ell_j)\zeta_{I_j}$，利用上一章的局部核下界，可知 $\|J_\mu k_{a_j}\|$ 也具有一致正下界，由此得第三项蕴含第二项。

最后设第二项成立。固定 $0\le\rho<1$，将输出限制在 $|z|\le\rho$ 的区域并在其补集取零，得到算子 $J_{\le\rho}$，其目标空间仍为 $L^2(\mu)$。由 Taylor 系数的平方可和性，对次数 $N$ 的多项式截断算子 $P_N$，有
$$
 \|J_{\le\rho}(I-P_N)\|
 \le\sqrt{\mu(\mathbb D)}\,\frac{\rho^{N+1}}{\sqrt{1-\rho^2}}
 \longrightarrow0 \qquad(N\to\infty).
$$
所以 $J_{\le\rho}$ 是紧算子。再令 $\mu_\rho=\mathbf1_{\{|z|>\rho\}}\mu$。任意 $0<h<1$ 下，小盒比不超过 $b_\mu(h)$；较大盒比不超过 $\mu_\rho(\mathbb D)/h$。因此
$$
 [\mu_\rho]_{\mathrm C}\le
       \max\{b_\mu(h),\,\mu_\rho(\mathbb D)/h\}.
 \tag{31.2}
$$
先取充分小的 $h$，再令 $\rho\uparrow1$。由于 $\mu$ 为开圆盘内的有限测度，边界尾部的总质量趋零，故 $[\mu_\rho]_{\mathrm C}\to0$。由嵌入定理，$\|J_\mu-J_{\le\rho}\|^2\le C[\mu_\rho]_{\mathrm C}\to0$，因此 $J_\mu$ 为紧算子的算子范数极限，亦为紧算子。$\square$

## 31.2 嵌入算子的本质范数

定义本质范数
$$
 \|J_\mu\|_{\mathrm{ess}}
 =\inf\{\|J_\mu-K\|:K:H^2\longrightarrow L^2(\mu)\ \text{为紧算子}\}.
$$
本质范数给出原算子到紧算子集合的算子范数距离。

**定理 31.2（本质范数的边界盒估计）。** 存在绝对常数 $c,C>0$，使
$$
 c\,\Lambda(\mu)\le \|J_\mu\|_{\mathrm{ess}}^2
              \le C\,\Lambda(\mu).
 \tag{31.3}
$$
此外，尾层的盒常数有精确极限 $\lim_{\rho\uparrow1}[\mu_\rho]_{\mathrm C}=\Lambda(\mu)$。

**证明。** 若 $h<1-\rho$，每个长度至多为 $h$ 的盒均包含于 $|z|>\rho$，因此截断不改变其质量，故 $[\mu_\rho]_{\mathrm C}\ge b_\mu(h)\ge\Lambda(\mu)$。另一方面，对固定的 $h$，由 (31.2) 可知截断测度的 Carleson 常数的上极限不超过 $b_\mu(h)$。令 $h\downarrow0$，即得所述尾部测度的盒常数极限。由于 $J_{\le\rho}$ 为紧算子，结合上一章的嵌入估计，
$$
 \|J_\mu\|_{\mathrm{ess}}^2
 \le\liminf_{\rho\uparrow1}\|J_\mu-J_{\le\rho}\|^2
 \le C\Lambda(\mu).
$$

若 $\Lambda(\mu)=0$，下界显然成立。否则取长度 $\ell_j\downarrow0$ 的弧 $I_j$ 使其盒比趋于 $\Lambda(\mu)$：先选取趋于零的长度上界，再在相应集合中取逼近上确界的弧。按上述方法取相应的 $a_j$ 与归一化核。任意紧算子 $K$ 均满足 $\|Kk_{a_j}\|\to0$，故
$$
 \|J_\mu-K\|\ge\liminf_j\|J_\mu k_{a_j}-Kk_{a_j}\|
               \ge\sqrt{c\,\Lambda(\mu)} .
$$
取下确界得到下界。式 (31.3) 的常数与盒形的归一化有关，通常不是精确等号。$\square$

## 31.3 有界非紧嵌入的例子

考虑沿正实半径的长度测度 $dr$。由盒公式可知，当弧包含该半径的方向时，盒质量与弧长之比恒为一。因此相应的嵌入有界但不紧。值得注意的是，每个单项式 $z^n$ 的像的范数为 $(2n+1)^{-1/2}$，确实趋于零。事实上，对任意有限盘内测度，由 $|z|^{2n}\to0$ 且被一支配，可得相同的趋零结论。不过，仅一组单项式的像趋于零不足以推出紧性；沿边界方向局部集中的归一化再生核则提供了适当的紧性检验。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　径向测度的截断常数。** 对上一章沿半径定义的测度 $d\mu=(1-r)^\beta\,dr$，取 $\beta\ge0$。对 $0\le\rho<1$，设 $\mu_\rho$ 为限制到 $r>\rho$ 的测度，精确求 $[\mu_\rho]_{\mathrm C}$，并给出相应嵌入算子的平方范数的量级。确定使完整嵌入为紧算子的 $\beta$。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　面积测量的奇异值。** 对归一化面积 $dA$，借助圆周正交性计算 $\|z^n\|_{L^2(dA)}$，说明 $J_\mu^*J_\mu$ 在单项式基下怎样作用。求 $J_\mu$ 的全部非零奇异值，并判断嵌入是否为 Hilbert–Schmidt 算子。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　趋于边界的离散测度。** 在 $z_j=1-2^{-j}$ 处赋予权重 $2^{-\gamma j}$（$j\ge1,\gamma>0$）。由盒质量直接确定有界性与紧性的条件，并说明 $\gamma=1$ 时去掉任意有限个原子仍不能使相应嵌入紧。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　径向测度的归一化核检验。** 对沿正实半径的 $dr$ 测度，取实数 $a\in(0,1)$，直接计算 $\int_0^1|k_a(r)|^2\,dr$，求 $a\uparrow1$ 时的极限，并与 $z^n$ 的像的范数相比较。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　添加紧嵌入测度后的本质范数。** 设 $\mu$ 为 Carleson 测度、$\nu$ 为消失 Carleson 测度。定义从 $L^2(\mu+\nu)$ 到 $L^2(\mu)\oplus L^2(\nu)$ 的自然等距映射，据此证明精确等式 $\|J_{\mu+\nu}\|_{\mathrm{ess}}=\|J_\mu\|_{\mathrm{ess}}$。

</div>
