# 第四十八章　面积只多了一点，能证明环面截面也只弯了一点吗

第47章表明，平坦复环面上的特殊 Lagrange 截面在固定斜率类里只能是仿射的，且面积差有准确的相位公式。刚性只回答面积差为零时会怎样；若模拟或测量给的是一个很小的正数，还需要定量估计。本章限定在 Hessian 已知不大的邻域，用 Fourier 模态控制线性部分，再把非线性误差吸收回去，得到面积差与整个弯曲量的双边界。

## 48.1　先证明相位的线性部分不会漏掉弯曲

沿用第47章的图，固定整数对称斜率矩阵 $A$ 与常平移 $c$，令周期势 $u$ 光滑。写
$$
 H=A+D^2u,\quad \theta(H)=\sum_i\arctan\lambda_i(H),\quad
 v(H)=\sqrt{\det(I+H^2)},\quad
 M_A=(I+A^2)^{-1},\quad L_Au=\operatorname{tr}(M_A D^2u).
$$
取环面为 $\mathbb R^n/\mathbb Z^n$，体积一。记 $|B|_{\rm F}$ 为矩阵的 Frobenius 范数，$\|D^2u\|_2^2$ 指 $\int |D^2u|_{\rm F}^2$。置 $a=\|A\|_{\rm op}$、$m_A=(1+a^2)^{-1}$，则 $m_AI\preceq M_A\preceq I$。

**引理 48.1（整个 Hessian 的频域控制）。** 对任意这样的周期势，
$$
        m_A\|D^2u\|_2\le\|L_Au\|_2\le\|D^2u\|_2.
\tag{48.1}
$$

**证明。** 在 $e^{2\pi i k\cdot x}$ 的 Fourier 模态上，Hessian 的乘子矩阵是 $-(2\pi)^2kk^{\mathsf T}$，其 Frobenius 范数为 $(2\pi)^2|k|^2$。$L_A$ 的乘子是 $-(2\pi)^2 k^{\mathsf T} M_Ak$，模长介于 $m_A(2\pi)^2|k|^2$ 与 $(2\pi)^2|k|^2$ 之间。逐模平方求和，得 (48.1)。这不是说每个点的单个迹都能控制 Hessian；这里用到了全环面的平方积分和周期模式。$\square$

## 48.2　非线性余项如何被小 Hessian 吸收

设 $C_A=a+1/2$，且 $|B|_{\rm F}\le1$。对 $H_t=A+tB$，差逆公式和矩阵范数乘法给
$$
 \|(I+H_t^2)^{-1}-(I+A^2)^{-1}\|_{\rm F}
       \le \|H_t^2-A^2\|_{\rm F}
       \le (2a+1)t\,|B|_{\rm F}.
$$
第一步用两个逆矩阵的算子范数都不超过一；第二步用不需交换性的分解 $H_t^2-A^2=H_t(H_t-A)+(H_t-A)A$。相位导数为 $D\theta(M)[B]=\operatorname{tr}((I+M^2)^{-1}B)$，沿 $t\in[0,1]$ 积分即可写成
$$
     \theta(A+B)-\theta(A)=\operatorname{tr}(M_AB)+R_A(B),\qquad
                    |R_A(B)|\le C_A |B|_{\rm F}^2.
\tag{48.2}
$$

**定理 48.2（面积差的局部双边证书）。** 假设 $\sup_x |D^2u(x)|_{\rm F}\le \delta_*=\min\{1,\ 1/\sqrt n,\ m_A/(2C_A)\}$，记 $V_*=[1+(a+1)^2]^{n/2}$。则面积差 $E(u)=\operatorname{Vol}(L_f)-v(A)$ 满足
$$
          \frac{m_A^2}{2\pi^2}\|D^2u\|_2^2\le E(u)
                         \le\frac{9V_*}{8}\|D^2u\|_2^2 .
\tag{48.3}
$$

**证明。** 由 (48.2)，$\|R_A(D^2u)\|_2\le C_A\delta_*\|D^2u\|_2\le (m_A/2)\|D^2u\|_2$。用 (48.1) 夹住线性部分，再用三角不等式和反三角不等式，有
$$
 \frac{m_A}{2}\|D^2u\|_2\le\|\theta(H)-\theta(A)\|_2
                                  \le\frac32\|D^2u\|_2.
$$
相位导数的矩阵系数的 Frobenius 范数至多 $\sqrt n$，所以相位差逐点至多 $\sqrt n\,\delta_*\le1$。在该范围有 $2z^2/\pi^2\le1-\cos z\le z^2/2$；下界来自 $\sin(|z|/2)\ge |z|/\pi$。再用 $1\le v(H)\le V_*$，代入 (47.5) 的面积差恒等式，即得 (48.3)。$\square$

因此，在已有小 Hessian 证书的前提下，面积差至多 $\varepsilon$ 给出弯曲的 $L^2$ 尺度至多常数乘 $\sqrt\varepsilon$。不能反过来以这条局部结果断言：只要面积差小，就已经自动有逐点的小 Hessian。全局排除局部尖峰要另外给出证据。

## 习题

<div data-mb-exercise="ch48-ex01">

**48.1　单频能量把椭圆方向显示出来。** 对 $u(x)=\epsilon\cos(2\pi k\cdot x)$、非零整数向量 $k$，求 $\|D^2u\|_2^2$、$\|L_Au\|_2^2$，写出范数比。

</div>

<div data-mb-exercise="ch48-ex02">

**48.2　同样长的波，方向不同。** 取 $n=2,A=\operatorname{diag}(0,2)$。分别令 $k=(1,0)$ 与 $(0,1)$，求练习 48.1 的范数比，并说明哪个方向的弯曲在相位里更不显眼。

</div>

<div data-mb-exercise="ch48-ex03">

**48.3　不要交换两个矩阵的乘积。** 对任意实对称 $H,A$，证明
$$
 \|(I+H^2)^{-1}-(I+A^2)^{-1}\|_{\rm F}
       \le (\|H\|_{\rm op}+\|A\|_{\rm op})\,\|H-A\|_{\rm F}.
$$
推导中不假设 $HA=AH$。

</div>

<div data-mb-exercise="ch48-ex04">

**48.4　相位均值不一定就是仿射相位。** 用 (48.2) 证明 $|\int[\theta(H)-\theta(A)]|\le C_A\|D^2u\|_2^2$。再证明在定理条件下，去掉真实相位的平均值后仍有 $\|\theta(H)-\int\theta(H)\|_2\ge(m_A/2)\|D^2u\|_2$。

</div>

<div data-mb-exercise="ch48-ex05">

**48.5　从面积预算反推势函数与位移。** 若符合定理条件且 $E(u)\le\varepsilon$，给出 $\|u-\overline u\|_2$ 和 $\|\nabla u\|_2$ 的显式上界，说明为何必须允许势函数的任意常数。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
