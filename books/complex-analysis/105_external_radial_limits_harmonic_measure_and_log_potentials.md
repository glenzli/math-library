# 第一百零五章　外径向极限、不变调和测度与对数位势

上一章建立了连通填充 Julia 集的外域与外单位圆盘之间的全局共形同构，使多项式迭代共轭于幂映射。本章利用有界全纯函数的几乎处处径向极限定理，将单位圆的归一化角度测度推前到 Julia 边界，构造其不变调和测度，并证明该测度的混合性与外域对数位势关系。上述构造无须预设边界为光滑曲线或为局部连通集。

## 105.1 从外圆周到 Julia 边界

保持第104章的设定：$p$ 首一、次数 $d\ge2$，$K=K_p$ 连通，$\Phi$ 为标准外域共形映射，$\Psi=\Phi^{-1}$。于是

$$
\Psi(w)=w+b_0+O(1/w),\qquad
p(\Psi(w))=\Psi(w^d)\quad(|w|>1).
$$

定义圆盘解析函数

$$
H(\zeta)=\Psi(1/\zeta)-1/\zeta\qquad(0<|\zeta|<1),
$$

利用 Laurent 展开可在 $\zeta=0$ 消去其奇点。所得全纯函数在单位圆盘内有界：在 $\zeta=0$ 附近，由展开即得有界性；对 $1<|w|\le2$，$\Psi(w)$ 亦一致有界，否则存在序列使 $\Psi(w_n)$ 趋于无穷，此时 $w_n=\Phi(\Psi(w_n))\to\infty$，与 $|w_n|\le2$ 矛盾。其余紧环带上的有界性则由连续性保证。

由第20、22章中有界解析函数的径向边界值结论（有界解析函数属于 $H^2$，其 Poisson 边界表示及几乎处处径向极限成立），$H$ 在圆周的几乎每个点有有限径向极限。取 $\zeta=r^{-1}e^{-i\theta}$，则 $r\downarrow1$ 对应于从圆盘内部沿角度 $-\theta$ 的径向趋近。角度反向保持 Lebesgue 测度，且 $1/\zeta=re^{i\theta}\to e^{i\theta}$，故存在满 Lebesgue 角度测度集合 $E\subseteq[0,2\pi)$，使

$$
\ell(\theta)=\lim_{r\downarrow1}\Psi(re^{i\theta})
$$

对 $\theta\in E$ 存在且有限。可将 $E$ 具体定义为径向值满足 Cauchy 条件的角度集合：对每个整数 $m\ge1$，存在整数 $k\ge1$，使一切有理半径 $r,s\in(1,1+1/k)$ 均满足 $|\Psi(re^{i\theta})-\Psi(se^{i\theta})|\le1/m$。这是由连续函数的可数个闭条件作可数交并得到的 Borel 集；利用径向变量的连续性，条件亦适用于所有相应实半径。由完备性，该条件等价于存在有限径向极限，并由径向极限定理知 $E$ 具有满测度。在 $E$ 上，$\ell$ 为连续函数序列 $\theta\mapsto\Psi((1+1/n)e^{i\theta})$ 的逐点极限，因而可测；在补集零测集上将其定义为一个固定的 $J_p$ 中的点，所得 $\ell$ 仍为 Borel 可测映射。

对于 $\theta\in E$，极限属于 $J=\partial K$。由于 $\Psi(re^{i\theta})$ 位于 $A_\infty$ 内，其极限不可能属于 $K$ 内部。若极限仍位于 $A_\infty$，则由 $\Phi$ 的连续性有 $\Phi(\ell(\theta))=e^{i\theta}$，与 $|\Phi|>1$ 矛盾。因此极限必位于边界。上述结论只保证几乎处处的径向落点，而未声称所有外角均具有径向极限。

## 105.2 外等势线测度的弱极限及不变性

记 $m$ 为圆周的归一均匀角度概率，定义

$$
\mu_r=(\theta\mapsto\Psi(re^{i\theta}))_*m,\qquad
\mu=\ell_*m.
$$

因外等势线在 $1<r\le2$ 时具有统一的模上界，对任意有界连续函数 $h:\mathbb C\to\mathbb R$，由几乎处处径向收敛及支配收敛定理得

$$
\int h\,d\mu_r\longrightarrow\int h\,d\mu.
$$

因此 $\mu_r$ 弱收敛于支撑在 Julia 边界上的概率测度 $\mu$。由归一化外共形坐标推前得到的这一边界测度，称为外域关于无穷远点的调和测度；在相应圆盘坐标下，它对应于关于圆盘中心的均匀圆周测度。

定义角度映射 $T(\theta)=d\theta$（模 $2\pi$）。圆周均匀测度在 $T$ 下不变，证明与第102章的角度倍增映射相同：角度积分扩大 $d$ 倍后恰分为 $d$ 个相等的周期积分。因此 $E\cap T^{-1}E$ 亦为满测度集。对于其中每个 $\theta$，令 $r\downarrow1$，利用

$$
p(\Psi(re^{i\theta}))=\Psi(r^d e^{id\theta}),
$$

及 $p$ 的连续性得到 $p(\ell(\theta))=\ell(T\theta)$，故两系统之间具有几乎处处的半共轭关系。因而对任意有界 Borel 函数 $h$，

$$
\int h(p(z))d\mu(z)=\int h(\ell(T\theta))dm(\theta)=\int h(\ell(\theta))dm(\theta)=\int h\,d\mu.
$$

即 $p_*\mu=\mu$。进一步取相应满测度集的有限或可数多个原像的交，可使各迭代次数对应的半共轭关系在同一满测度集上成立。

## 105.3 角度混合性传给边界测度

在圆周上，对任意复数值 $G,H\in L^2(m)$，角度幂映射满足

$$
\int G(T^n\theta)H(\theta)\,dm(\theta)
\longrightarrow\int G\,dm\int H\,dm.
$$

先对三角多项式证明该结论。相关积分中各项指数函数为 $e^{i(kd^n+\ell)\theta}$，只有当 $kd^n+\ell=0$ 时其角度积分为一。对固定的有限频率集合，在充分大的 $n$ 下，非零 $k$ 不可能满足该等式，因而极限仅含两个常数项的乘积。一般的 $G,H$ 可由三角多项式在 $L^2(m)$ 中逼近。由不变性有 $\|G\circ T^n\|_2=\|G\|_2$，Cauchy–Schwarz 不等式使逼近相关积分的误差对 $n$ 一致。例如采用 $G_0,H_0$ 逼近时，误差至多为 $\|G-G_0\|_2\|H\|_2+\|G_0\|_2\|H-H_0\|_2$；边缘积分的误差也可由 $L^2$ 范数控制，令逼近误差趋零即得一般结论。

取任意有界 Borel 函数 $g,h$ 定义在 $J$ 上，并令 $G=g\circ\ell,H=h\circ\ell$，二者均属于 $L^2(m)$。由几乎处处半共轭及 $\mu$ 的定义，

$$
\int_Jg(p^{\circ n}(z))h(z)\,d\mu(z)
\longrightarrow\int_J g\,d\mu\int_J h\,d\mu.
$$

上述相关极限确立了 Julia 边界上的不变概率测度关于有界观测量的混合性。外角落点映射一般不一定单射，但该证明仅依赖于角度系统的测度不变性及半共轭关系，不要求落点映射一一对应。

## 105.4 外域的对数位势

对固定 $z\in\mathbb C$，定义 $\Psi$ 的一个辅助解析函数

$$
L_z(\zeta)=\zeta\bigl(z-\Psi(1/\zeta)\bigr)\qquad(0<|\zeta|<1).
$$

在零点它解析延拓且 $L_z(0)=-1$。若 $z\in A_\infty$，由于 $\Psi$ 是外域双射，$L_z$ 在圆盘内恰有一个零点 $\zeta_0=1/\Phi(z)$（为单根，因为 $\Psi$ 共形）。对 $1<r<|\Phi(z)|$，令 $R=1/r>|\zeta_0|$，则在半径 $R$ 的圆周上没有零点。Jensen 公式给出

$$
\frac1{2\pi}\int_0^{2\pi}\log|L_z(Re^{i\theta})|d\theta
=\log|L_z(0)|+\log(R/|\zeta_0|)=\log(R/|\zeta_0|).
$$

因为 $|L_z(Re^{i\theta})|=R|z-\Psi(re^{-i\theta})|$，移去 $\log R$ 项后即得

$$
\int_{\mathbb C}\log|z-\xi|d\mu_r(\xi)=\log|\Phi(z)|.
$$

对于 $z\in A_\infty$，当 $r\downarrow1$ 时，相应等势线与固定点 $z$ 的距离具有统一正下界。否则存在 $r_n\downarrow1,\theta_n$ 使 $\Psi(r_ne^{i\theta_n})\to z$，再由 $\Phi$ 的连续性得 $|\Phi(z)|=1$，矛盾。结合上述等势线的统一模界，对数核在等势线上一致有界。利用径向极限及支配收敛定理，在上式中令 $r\downarrow1$，得

$$
\boxed{\int_J\log|z-\xi|\,d\mu(\xi)=\log|\Phi(z)|=G_p(z),\quad z\in A_\infty.}
$$

若 $z$ 位于 $K$ 内部，则 $L_z$ 在单位圆盘内无零点，Jensen 公式右端为零，故等势线位势为 $-\log R=\log r$。又因 $z$ 到外域的距离严格为正，可再次应用支配收敛定理，得 $\int_J\log|z-\xi|\,d\mu(\xi)=0$。该方法不能直接处理 $z$ 位于 Julia 边界时的对数核奇性，因此这里只建立外域及填充集内部的位势等式，而未断言边界上每点的积分收敛性。

## 105.5 习题

<div data-mb-exercise="ch105-ex01">

证明 $H(\zeta)=\Psi(1/\zeta)-1/\zeta$ 在单位圆盘解析且有界，并从径向极限定理导出 $\ell$ 几乎处处存在且落在 Julia 边界。

</div>

<div data-mb-exercise="ch105-ex02">

证明外等势线上的概率测度 $\mu_r$ 弱收敛于 $\mu=\ell_*m$，并证明 $\mu$ 是多项式的不变概率。

</div>

<div data-mb-exercise="ch105-ex03">

先对三角多项式证明角度 $d$ 倍增的混合性，再用 $L^2$ 逼近证明一般混合性，由半共轭推导 $\mu$ 下的有界观测混合性。

</div>

<div data-mb-exercise="ch105-ex04">

对固定 $z\in A_\infty$，核对 $L_z$ 的零点数和 Jensen 公式的常数，证明当 $1<r<|\Phi(z)|$ 时，外等势线测度 $\mu_r$ 在 $z$ 处的对数位势等于 $\log|\Phi(z)|$，并传到极限测度。

</div>

<div data-mb-exercise="ch105-ex05">

对固定 $z\in\operatorname{int}K$，用同一个 $L_z$ 的无零性质算出等势线位势及其极限。说明为何此论证不能未经修改就用于边界 $z\in J$。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
