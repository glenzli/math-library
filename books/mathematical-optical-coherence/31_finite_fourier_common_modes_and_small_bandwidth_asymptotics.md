# 第三十一章　有限 Fourier 变换与共同微分模态，如何读出小带宽时的谱阶数

第三十章证明区间 sinc 算子与 Legendre 的一个有界乘法扰动交换，但只知道所有共同本征值为正，并未求出其数值。小带宽提供了一个容易辨认但并不平凡的极限：微分算子趋向 Legendre 算子，积分算子却同时趋于零。我们本章通过有限 Fourier 积分算子建立三个算子的共同模态，再对微分本征分支作扰动展开，最后利用 Legendre 正交性中消失的低次矩，求积分本征值的第一个非零幂次及其常数。这里按微分算子的本征值顺序标记共同分支，不预设积分本征值的全局排序与之相同。

## 31.1　有限 Fourier 算子及其正规性

沿用区间 $[-1,1]$、Lebesgue 测度，记 $c>0$。定义有限 Fourier 算子
$$
 (F_cf)(x)=\int_{-1}^1 e^{icxy}f(y)\,dy .
 \tag{31.1}
$$
这是 Hilbert–Schmidt 算子，其伴随核为 $e^{-icxy}$。直接计算
$$
 (F_c^*F_c)(x,y)=\int_{-1}^1 e^{ict(y-x)}dt
              =\frac{2\sin(c(x-y))}{c(x-y)} ,
$$
在 $x=y$ 时取连续值 $2$。$F_cF_c^*$ 有相同的核，因此 $F_c$ 正规（即与其伴随交换），并且
$$
 K_c=\frac c{2\pi}F_c^*F_c .
 \tag{31.2}
$$
这里 $K_c$ 是 (30.1) 的 sinc 积分算子。由第三十章 $K_c$ 无零空间，$F_c$ 也无零空间。

**引理 31.1（有限 Fourier 与微分算子的交换）。** 以第三十章定义的自伴实现
$L_c=-((1-x^2)\partial_x)'+c^2x^2$（按 (30.3) 的域理解），对每个 $f\in\mathcal D(L_c)$，
$$
 F_c f\in\mathcal D(L_c),\qquad L_c F_cf=F_c L_cf.
 \tag{31.3}
$$

**证明。** 首先计算核 $E=e^{icxy}$：
$$
 L_{c,x}E
 =[c^2y^2(1-x^2)+2icxy+c^2x^2]E .
$$
这对 $x,y$ 对称，故 $L_{c,x}E=L_{c,y}E$。对多项式 $f$，可将导数移入积分，再按第三十章相同的积分分部法（两个端点的权重 $1-y^2$ 为零），得交换性。$F_cf$ 光滑，属于该自伴域。一般域中用多项式在图范数中稠密、$F_c$ 有界及 $L_c$ 闭性延拓，步骤同定理30.3。证毕。

第三十章已证明 $L_c$ 每个本征空间恰一维，存在实正交归一本征基。在 $c=0$ 时，它是 Legendre 基。依微分算子本征值从小到大排列，记
$$
 L_c\psi_n=\chi_n(c)\psi_n,\quad
 F_c\psi_n=\zeta_n(c)\psi_n,\quad
 K_c\psi_n=\lambda_n(c)\psi_n .
 \tag{31.4}
$$
交换性使 $F_c$ 在每个一维本征空间上的作用也是标量；由 (31.2) 或范数恒等式，$\lambda_n(c)=c|\zeta_n(c)|^2/(2\pi)>0$。共同基的奇偶性与有限 Fourier 核也相容：若 $\psi_n$ 为实偶函数，$\zeta_n$ 实；若为实奇函数，$\zeta_n$ 纯虚。这里没有使用 $\lambda_n$ 依 $n$ 排列递减的任何断言。

## 31.2　微分本征分支靠近 Legendre 多项式

设 $p_n=\sqrt{(2n+1)/2}P_n$ 为归一 Legendre 多项式，$P_n(1)=1$，有 $L_0p_n=\omega_n p_n$，$\omega_n=n(n+1)$。记有界乘法算子 $X_2 f=x^2 f$，则 $L_c=L_0+c^2X_2$。

**定理 31.2（小参数本征展开）。** 对固定 $n$，选取小 $c>0$ 时实归一分支的符号使 $\langle p_n,\psi_n\rangle>0$。有
$$
 \|\psi_n(c)-p_n\|_2=O(c^2),\qquad
 \chi_n(c)=\omega_n+c^2 d_n+O(c^4),\qquad
 d_n=\int_{-1}^1x^2p_n(x)^2dx.
 \tag{31.5}
$$

**证明。** 有界乘法的范数至多一，由极小极大原理，按次序的本征值满足 $\omega_n\le\chi_n(c)\le\omega_n+c^2$。对固定 $n$，记间隙 $\gamma_n=\min_{j\ne n}|\omega_j-\omega_n|>0$。分解 $\psi_n=a_np_n+r_n$，$r_n\perp p_n$。在 $p_n^\perp$ 上，$L_0-\chi_n(c)$ 的逆范数至多 $2/\gamma_n$（只要 $c^2<\gamma_n/2$）。将本征方程投影到此子空间得
$(L_0-\chi_n(c))r_n=-c^2P_{p_n^\perp}X_2\psi_n$，
故 $\|r_n\|\le2c^2/\gamma_n$。归一性和符号选择给 $a_n=\sqrt{1-\|r_n\|^2}=1+O(c^4)$，得到第一式。再投影到 $p_n$：
$(\chi_n(c)-\omega_n)a_n
=c^2\langle p_n,X_2\psi_n\rangle
=c^2(a_n d_n+\langle p_n,X_2r_n\rangle)$。
除以 $a_n$ 并用 $\|r_n\|=O(c^2)$ 得第二式。证毕。

对 $n$ 的依赖可从 Legendre 递推公式读出。令
$$
 b_n=\frac{n}{\sqrt{(2n-1)(2n+1)}}\ (n\ge1),\qquad b_0=0 .
$$
归一 Legendre 多项式满足 $x p_n=b_{n+1}p_{n+1}+b_n p_{n-1}$（零项省略），故 $d_n=\|xp_n\|_2^2=b_{n+1}^2+b_n^2$。例如 $d_0=1/3$、$d_1=3/5$。

## 31.3　低次矩消失给积分本征值的首项

定义 $m_n=\int_{-1}^1x^n p_n(x)dx>0$。由于 $p_n$ 与次数小于 $n$ 的多项式正交，若 $a_n^{\rm lead}>0$ 是 $p_n$ 最高次项系数，则 $x^n-(a_n^{\rm lead})^{-1}p_n$ 次数小于 $n$，故 $m_n=(a_n^{\rm lead})^{-1}$。由 Legendre 的 Rodrigues 公式，$P_n$ 最高项系数为 $(2n)!/(2^n(n!)^2)$，所以
$$
 m_n=\frac{2^n(n!)^2}{(2n)!}\sqrt{\frac2{2n+1}}.
 \tag{31.6}
$$

**定理 31.3（小带宽的积分谱首项）。** 对固定 $n\ge0$，
$$
 \zeta_n(c)=\frac{(ic)^n}{n!}m_n^2+O(c^{n+1}),\qquad
 \lambda_n(c)=\frac{m_n^4}{2\pi(n!)^2}c^{2n+1}
                 +O(c^{2n+2}),\quad c\downarrow0.
 \tag{31.7}
$$

**证明。** 用 $F_c\psi_n=\zeta_n\psi_n$ 取与实函数 $p_n$ 的标量积：
$$
 \zeta_n(c)\langle p_n,\psi_n\rangle
   =\int_{-1}^1\!\int_{-1}^1 p_n(x)e^{icxy}\psi_n(y)\,dy\,dx .
$$
对核展开到 $n$ 次：$e^{icxy}=\sum_{j=0}^n(icxy)^j/j!+O(c^{n+1})$，其中误差在单位方形一致。低次项 $j<n$ 由于 $\int p_n(x)x^jdx=0$ 全消失；第 $n$ 项为 $(ic)^n m_n\int y^n\psi_n(y)dy/n!$。由 (31.5)，$\int y^n\psi_n(y)dy=m_n+O(c^2)$，且 $\langle p_n,\psi_n\rangle=1+O(c^4)$。核的余项积分为 $O(c^{n+1})$，因为两个函数的 $L^1$ 范数由它们的单位 $L^2$ 范数控制。除去趋于一的内积得到第一式。应用 $\lambda_n(c)=c|\zeta_n(c)|^2/(2\pi)$ 得第二式。证毕。

**例题 31.4。** 对 $n=0,1,2$，相应 $m_0=\sqrt2$、$m_1=\sqrt{2/3}$、$m_2=\frac23\sqrt{2/5}$，故
$$
 \lambda_0(c)\sim\frac{2c}{\pi},\quad
 \lambda_1(c)\sim\frac{2c^3}{9\pi},\quad
 \lambda_2(c)\sim\frac{8c^5}{2025\pi}.
$$
每个固定模态在小带宽下按不同奇幂趋零。这个逐固定 $n$ 的结果并未说明可把它作为对全部无限多个模态同时有效的统一渐近。在下一章我们将考察这些共同谱分支如何随 $c$ 改变，并求一个精确的导数恒等式。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 从 (31.1) 核直接求 $F_c^*$，并证明 $F_c^*F_c=F_cF_c^*$ 及 (31.2)。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对实偶函数与实奇函数分别写出 $F_c$ 的余弦和正弦部分，说明其共同本征值 $\zeta_n$ 的实性或纯虚性。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 利用 $p_0=1/\sqrt2$、$p_1=\sqrt{3/2}\,x$ 直接积分求 $d_0,d_1$，再利用 (31.6) 求前两个积分模态的首项。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 对 $n=2$，用 $p_2=\sqrt{5/2}(3x^2-1)/2$ 直接求 $m_2$ 并核对例题31.4 中的常数。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 若 $f$ 与一切次数小于 $n$ 的多项式正交且 $\|f\|_2=1$，证明 $\|F_c f\|_2=O(c^n)$（对固定 $n$ 统一于这样的 $f$）。说明这比已知 $\|F_c\|$ 有界多出了什么信息。

</div>
