# 第三十一章　测量虽然有界，为什么还可能存在甩不掉的边界峰

有界嵌入保证任何一个单位范数的 Hardy 函数不会用掉无限测量权重，但没有保证一整群函数能用同一批有限维近似。如果一组尖峰越来越靠近边界、每一座峰仍然能贡献固定大小的读数，那么测量算子就留着一块无法丢掉的尾巴。本章分别切掉盘内部分和边界尾层，证明是否能丢掉那块尾巴，取决于小盒中的权重比是否**一致趋零**。

## 31.1 用两种读数描述消失

设 $\mu$ 是[上一章](30_hardy_carleson_embedding_and_kernel_testing.md)的有限 Carleson 测度，$J_\mu:H^2\to L^2(\mu)$ 是自然嵌入。令
$$
 b_\mu(h)=\sup_{0<m(I)\le h}\frac{\mu(S(I))}{m(I)},\qquad
 \Lambda(\mu)=\lim_{h\downarrow0}b_\mu(h).
 \tag{31.1}
$$
这极限存在且有限，因为 $b_\mu$ 随 $h$ 增加不减、并受 $[\mu]_{\mathrm C}$ 控制。若 $\Lambda(\mu)=0$，称为**消失 Carleson 测度**。极限要求覆盖所有角方向，不能只把一个固定弧心钉住。

**定理 31.1（紧嵌入判据）。** 下列三项等价：
1. $J_\mu$ 是紧算子。
2. $\Lambda(\mu)=0$。
3. 当 $|a|\uparrow1$ 时，$\|J_\mu k_a\|_{L^2(\mu)}\to0$，不限制 $a$ 的角方向。

**证明。** 归一化核在 $|a|\uparrow1$ 时弱趋于零：对每个多项式 $p$，
$$
 |\langle p,k_a\rangle|
   =\sqrt{1-|a|^2}\,|p(a)|\longrightarrow0,
$$
而核的范数总为一，故由多项式稠密性可换成任意 $H^2$ 函数。紧算子将这个有界弱零族送到范数零族：否则有一列像远离零，从紧性抽出范数收敛子列，其弱极限必须是零，矛盾。由此得第一项蕴含第三项。若第二项失败，就有一列长度 $\ell_j\downarrow0$ 的弧 $I_j$ 使盒比有统一正下界；取 $a_j=(1-\ell_j)\zeta_{I_j}$，上一章的局部核下界迫使 $\|J_\mu k_{a_j}\|$ 也有正下界，所以第三项蕴含第二项。

最后设第二项成立。固定 $\rho<1$，将输出截在 $|z|\le\rho$ 内，得到算子 $J_{\le\rho}$，仍以 $L^2(\mu)$ 为目标。由 Taylor 系数平方可和，次数 $N$ 后的多项式截断 $P_N$ 给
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
先取 $h$ 小，再让 $\rho\uparrow1$；因 $\mu$ 有限且测量只在开盘内，尾层总质量趋零，所以 $[\mu_\rho]_{\mathrm C}\to0$。由嵌入定理，$\|J_\mu-J_{\le\rho}\|^2\le C[\mu_\rho]_{\mathrm C}\to0$，故 $J_\mu$ 是紧算子的算子范数极限。$\square$

## 31.2 不能压缩的部分还有多大

定义本质范数
$$
 \|J_\mu\|_{\mathrm{ess}}
 =\inf\{\|J_\mu-K\|:K:H^2\longrightarrow L^2(\mu)\ \text{为紧算子}\}.
$$
这量的是用任何紧设备替代测量时，最坏输入上无法消掉的差。

**定理 31.2（本质范数的边界刻度）。** 存在绝对常数 $c,C>0$，使
$$
 c\,\Lambda(\mu)\le \|J_\mu\|_{\mathrm{ess}}^2
              \le C\,\Lambda(\mu).
 \tag{31.3}
$$
此外，尾层的盒常数有精确极限 $\lim_{\rho\uparrow1}[\mu_\rho]_{\mathrm C}=\Lambda(\mu)$。

**证明。** 若 $h<1-\rho$，每个长度至多 $h$ 的盒全部落在 $|z|>\rho$，其质量没有被截掉，故 $[\mu_\rho]_{\mathrm C}\ge b_\mu(h)\ge\Lambda(\mu)$。另一方面固定 $h$，从 (31.2) 得截断常数的上极限不超过 $b_\mu(h)$。让 $h\downarrow0$，得到尾盒极限。因 $J_{\le\rho}$ 紧，结合上章嵌入界，
$$
 \|J_\mu\|_{\mathrm{ess}}^2
 \le\liminf_{\rho\uparrow1}\|J_\mu-J_{\le\rho}\|^2
 \le C\Lambda(\mu).
$$

若 $\Lambda(\mu)=0$，下界显然。否则取 $\ell_j\downarrow0$ 的弧 $I_j$，使盒比趋于 $\Lambda(\mu)$（先选长度上限趋零，再在该上限下取近上确界）。如上取相应 $a_j$ 与核。任意紧 $K$ 满足 $\|Kk_{a_j}\|\to0$，故
$$
 \|J_\mu-K\|\ge\liminf_j\|J_\mu k_{a_j}-Kk_{a_j}\|
               \ge\sqrt{c\,\Lambda(\mu)} .
$$
取下确界得到下界。式 (31.3) 的常数与盒形的归一化有关，通常不是精确等号。$\square$

## 31.3 一个有界但不紧的简单测量

沿实半径用一维长度 $dr$ 测量。由盒公式，其盒质量除以弧长恒为一（只要弧包含该半径的方向）；于是测量有界但不紧。反直觉的是每个单独的高次幂 $z^n$ 的测量范数却为 $(2n+1)^{-1/2}$，确实趋零。事实上对任意有限盘内测度，$|z|^{2n}\to0$ 且被一支配，都有这一现象。紧性要对整个单位球一致控制；一组单项式虽然看见越来越细的频率，却没有模拟一整个角方向中的集中尖峰。归一化核正是这种反例中该用的测试。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　边界尾层的幂次。** 对上一章沿半径的测量 $d\mu=(1-r)^\beta\,dr$，取 $\beta\ge0$。设 $\mu_\rho$ 为 $r>\rho$ 的截出部分，精确求 $[\mu_\rho]_{\mathrm C}$，并给出相应测量算子平方范数的阶。哪些 $\beta$ 使完整嵌入紧？

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　面积测量的奇异值。** 对归一化面积 $dA$，借助圆周正交性计算 $\|z^n\|_{L^2(dA)}$，说明 $J_\mu^*J_\mu$ 在单项式基下怎样作用。求 $J_\mu$ 的全部非零奇异值，并判断嵌入是否为 Hilbert–Schmidt 算子。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　越来越靠边的一串点。** 在 $z_j=1-2^{-j}$ 上放权 $2^{-\gamma j}$（$j\ge1,\gamma>0$）。用盒质量直接判断有界与紧性的分界，并说明 $\gamma=1$ 时不能靠去掉有限个原子把测量变成紧算子。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　一个能打破单项式直觉的核。** 对沿正实半径的 $dr$ 测量，取 $a\in(0,1)$ 为实数，直接计算 $\int_0^1|k_a(r)|^2\,dr$，观察 $a\uparrow1$ 的极限。与 $z^n$ 的测量范数比较。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　添一项紧测量，本质范数真的不变。** 设 $\mu$ 是 Carleson 测度、$\nu$ 是消失 Carleson 测度。定义从 $L^2(\mu+\nu)$ 到 $L^2(\mu)\oplus L^2(\nu)$ 的自然等距映射，借此证明 $\|J_{\mu+\nu}\|_{\mathrm{ess}}=\|J_\mu\|_{\mathrm{ess}}$，不是只差一个常数。

</div>
