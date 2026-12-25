# 第一百三十一章 球面四次延拓的复值二阶谱与平面波相位局部稳定性

第129章证明三维球面延拓的锐四次不等式和极值函数的模刚性，但未穷尽所有复相位。现在利用上一章逆弦长核的精确球谐谱，完整计算常数极值附近的复值二阶变分。所得二次型的零方向恰来自复常数倍和物理空间平移；在剔除它们之后存在严格谱隙，从而得到相对于平面波相位族的局部定量稳定性。

## 131.1 范数规范与二次型展开的卷积恒等式

延续 $Ef(x)=\int_{S^2}e^{ix\cdot\omega}f(\omega)d\sigma$ 的规范，记

$$
J(f)=\|f\sigma*f\sigma\|_2^2=(2\pi)^{-3}\|Ef\|_4^4,\qquad
\mathfrak D(f)=2\pi\|f\|_2^4-J(f)\ge0 .
$$

第129章锐不等式还给混合卷积双线性界

$$
\|g\sigma*h\sigma\|_2
=(2\pi)^{-3/2}\|Eg\,Eh\|_2
\le\sqrt{2\pi}\|g\|_2\|h\|_2
$$

由 Plancherel、Hölder 和两次延拓估计得到。可先对有界 $g,h$ 验证等式，再对 $L^2$ 输入密度逼近。故以下多项式展开在球面的整个 $L^2$ 空间中有意义。

令 $C=\sigma*\sigma$、$B_h=\sigma*h\sigma$、$D_h=h\sigma*h\sigma$。第128章给 $C(\zeta)=2\pi/|\zeta|$ 当 $0<|\zeta|<2$，其他位置的值可在零测边界任意确定。在球面定义核算子

$$
(Kh)(\omega)=\int_{S^2}\frac{2\pi}{|\omega-\eta|}h(\eta)d\sigma(\eta),
$$

由第130章知本征值 $k_l=8\pi^2/(2l+1)$，且 $K$ 在 $L^2$ 有界。记反极点算子 $Ah(\omega)=h(-\omega)$。需要三个精确恒等式：

$$
\begin{aligned}
\|B_h\|_2^2&=\int h(\omega)\overline{(Kh)(\omega)}d\sigma(\omega),\\
\int C(\zeta) D_h(\zeta)d\zeta&=\int h(\omega)(KA h)(\omega)d\sigma(\omega),\\
\int C(\zeta) B_h(\zeta)d\zeta&=8\pi^2\int h\,d\sigma.
\end{aligned}
$$

先对有界 $h$ 证明第二式：密度推前定义给 $\int C D_h=\iint C(\omega+\eta)h(\omega)h(\eta)d\sigma(\omega)d\sigma(\eta)$。因为 $C(\omega+\eta)=2\pi/|\omega+\eta|$ 对几乎全部球面点对成立，异常的重合与反极点集为零测集；且绝对积分有限，因为逆弦长核每行绝对积分有限。换 $\eta\mapsto-\eta$ 得第二式。第三式的推前同理，只需一方函数为 $1$，另一方为 $h$；常数函数的 $K$ 本征值为 $8\pi^2$，故得到所求。

第一式需谨慎处理卷积分布。取偶的非负光滑近似恒等 $\rho_\epsilon$，支撑半径 $\epsilon$。因为 $B_h\in L^2$，有 $\int B_h\overline{B_h*\rho_\epsilon}\to\|B_h\|_2^2$。对有限光滑核反演或逐次 Fubini，此积分等于

$$
\iint h(\omega)\overline{h(\eta)}
(C*\rho_\epsilon)(\omega-\eta)d\sigma(\omega)d\sigma(\eta).
$$

具体地，把两个 $B_h$ 展开为 $\sigma$ 与 $h\sigma$ 的卷积；两个未加权球面变量的差的密度等于 $C$（面积测度为偶），其余就是 $h$ 的两个点差。对 $|\zeta|\ge2\epsilon$，有 $(C*\rho_\epsilon)(\zeta)\le4\pi/|\zeta|$；对 $0<|\zeta|<2\epsilon$，取按固定光滑核伸缩的 $\rho_\epsilon$，上界为常数乘 $\epsilon^{-3}\int_{|w|\le3\epsilon}|w|^{-1}dw\le C_0/\epsilon\le2C_0/|\zeta|$。因而其球面双变量表达受可积逆弦长核控制。除 $|\omega-\eta|=0,2$ 的零测点对外，密度处处连续且收敛为 $2\pi/|\omega-\eta|$；用支配收敛得第一式。三式再由混合卷积界与 $K$ 的 $L^2$ 有界性推广到所有 $L^2$ 函数。

## 131.2 复值二阶变分的精确对角式

将 $f=1+h$，$h=a+ib$，其中 $a,b$ 为球面实函数。记 $m_a=\int a\,d\sigma$。因为

$$
f\sigma*f\sigma=C+2B_h+D_h,
\quad
\|1+h\|_2^2=4\pi+2m_a+\|h\|_2^2,
$$

将亏损展开至二次项。常数项消失，因为 $J(1)=32\pi^3=2\pi(4\pi)^2$。线性项也消失：范数部分为 $32\pi^2 m_a$，卷积部分为 $4\operatorname{Re}\int C B_h=32\pi^2m_a$。二次项因此为

$$
Q(h)=16\pi^2\|h\|_2^2+8\pi m_a^2
-4\|B_h\|_2^2-2\operatorname{Re}\int C D_h .
$$

由第1节恒等式，把 $a,b$ 按实球谐投影 $a_l,b_l$ 分解。实球谐次数 $l$ 的反极点作用为 $(-1)^l$，因为它来自次数 $l$ 的齐次多项式。又 $K$ 的系数 $k_l=8\pi^2/(2l+1)$，故

$$
\begin{aligned}
\|B_h\|_2^2
&=\sum_{l\ge0}k_l(\|a_l\|_2^2+\|b_l\|_2^2),\\
\operatorname{Re}\int C D_h
&=\sum_{l\ge0}(-1)^l k_l(\|a_l\|_2^2-\|b_l\|_2^2).
\end{aligned}
$$

其中第一式实、虚混合项由自伴性抵消，第二式为实部故仅保留平方项。因 $a_0=m_a/(4\pi)$，有 $m_a^2=4\pi\|a_0\|_2^2$。将这些项合并，常数模式 $a_0,b_0$ 的系数均精确消失；非零次数为

$$
\boxed{
Q(h)=16\pi^2\sum_{l\ge1}
\left[
\left(1-\frac{2+(-1)^l}{2l+1}\right)\|a_l\|_2^2+
\left(1-\frac{2-(-1)^l}{2l+1}\right)\|b_l\|_2^2
\right].
}
$$

特别 $l=1$ 时实部系数为 $16\pi^2(1-1/3)=32\pi^2/3$，虚部系数为零。$l=2$ 时实部系数为 $32\pi^2/5$、虚部为 $64\pi^2/5$。其余次数的两个正系数均不小于 $32\pi^2/5$。所以二次型零空间恰为

$$
\mathcal T=\{A+iB+i p\cdot\omega:A,B\in\mathbb R,\ p\in\mathbb R^3\}.
$$

常数的实、虚方向对应复常数倍；虚一次球谐方向对应 $e^{ip\cdot\omega}$ 的一阶相位变化。若 $h$ 在实 Hilbert 内积下与 $\mathcal T$ 正交，即 $a_0=b_0=b_1=0$，则有严格谱隙

$$
\boxed{Q(h)\ge \frac{32\pi^2}{5}\|h\|_2^2.}
$$

## 131.3 二阶近似的统一余项

上述计算并非只对有界光滑小扰动有效。实际上 $L^2$ 中有

$$
\mathfrak D(1+h)=Q(h)+O(\|h\|_2^3+\|h\|_2^4).
$$

为验证，范数部分仅余 $8\pi m_a\|h\|_2^2+2\pi\|h\|_2^4$，由 $|m_a|\le\sqrt{4\pi}\|h\|_2$ 给所需估计。卷积部分由展开 $\|C+2B_h+D_h\|_2^2$，在二次以上只剩 $4\operatorname{Re}\langle B_h,D_h\rangle$ 和 $\|D_h\|_2^2$。第1节双线性界给 $\|B_h\|_2\le C_1\|h\|_2$、$\|D_h\|_2\le C_2\|h\|_2^2$，故同样余项成立。于是存在 $\delta>0$，使 $\|h\|_2\le\delta$ 且垂直 $\mathcal T$ 时，

$$
\mathfrak D(1+h)\ge\frac{16\pi^2}{5}\|h\|_2^2 .
$$

这是未调参前在切空间正交方向上的局部强稳定性。

## 131.4 消去相位与复常数倍的局部调参

定义平面波相位族

$$
\mathcal M=\{c e^{ip\cdot\omega}:c\in\mathbb C,\ p\in\mathbb R^3\}
$$

（包含零函数）。第129章已知这些都达到锐不等式；这里不假设已证明整个复极值集合只有此族。亏损在相位平移下不变，在乘常数下四次齐次：

$$
\mathfrak D(c e^{ip\cdot\omega}g)=|c|^4\mathfrak D(g).
$$

因为 $E(e^{ip\cdot\omega}g)(x)=Eg(x+p)$，保持延拓 $L^4$ 范数，输入 $L^2$ 范数亦保持。

给定 $f$ 在 $L^2$ 中足够接近 $1$，我们寻找小的实参数 $s,t,p$，使

$$
h(\omega)=e^{-s-it-ip\cdot\omega}f(\omega)-1
$$

垂直 $\mathcal T$。这相当于五个实方程

$$
\Phi(f,s,t,p)=
\left(\int\operatorname{Re}h,\ \int\operatorname{Im}h,\
\int\omega_1\operatorname{Im}h,\ \int\omega_2\operatorname{Im}h,\
\int\omega_3\operatorname{Im}h\right)=0 .
$$

积分均对 $\sigma$。把复 $L^2$ 视为实 Banach 空间，$\Phi$ 在 $(1,0,0,0)$ 附近光滑，因为指数乘子对有限维参数的导数都一致有界，积分泛函连续。此处 $\Phi=0$，对参数的微分为 $h$ 的变化 $-ds-i\,dt-i\,dp\cdot\omega$。由 $\int\omega_i=0$、$\int\omega_i\omega_j=(4\pi/3)\delta_{ij}$，其矩阵为

$$
\operatorname{diag}(-4\pi,-4\pi,-4\pi/3,-4\pi/3,-4\pi/3),
$$

可逆。应用参数依赖的隐函数定理（在 Banach 空间中的通常隐函数定理作为输入），当 $f$ 足够接近 $1$ 时，存在连续依赖于 $f$ 的小参数使 $\Phi=0$，因而 $h$ 垂直 $\mathcal T$ 且 $h$ 的 $L^2$ 范数趋零。

## 131.5 局部定量稳定性的结论与边界

由第4节，$f=c e^{ip\cdot\omega}(1+h)$，其中 $c=e^{s+it}$，$|c|$ 足够接近一、$h$ 小且垂直 $\mathcal T$。故由第3节和不变性，

$$
\mathfrak D(f)=|c|^4\mathfrak D(1+h)
\ge \tfrac{16\pi^2}{5}|c|^4\|h\|_2^2.
$$

又因 $c e^{ip\cdot\omega}\in\mathcal M$，

$$
\operatorname{dist}_{L^2}(f,\mathcal M)
\le\|f-c e^{ip\cdot\omega}\|_2=|c|\|h\|_2.
$$

故存在严格正常数 $c_*$ 与邻域 $\|f-1\|_2\le\delta_*$，使

$$
\boxed{\mathfrak D(f)\ge c_*\operatorname{dist}_{L^2}(f,\mathcal M)^2.}
$$

由乘非零常数和线性相位的不变性，可以将结论移动到任意非零平面波极值附近：若 $f$ 与 $c_0 e^{ip_0\cdot\omega}$ 的距离至多 $\delta_*|c_0|$（其中 $c_0\ne0$），则应用于 $g=e^{-ip_0\cdot\omega}f/c_0$，得

$$
\mathfrak D(f)\ge c_* |c_0|^2
\operatorname{dist}_{L^2}(f,\mathcal M)^2.
$$

乘 $(2\pi)^3$ 可换回延拓范数四次亏损。该结论给出复函数靠近已知极值族时的局部平方稳定性，并且不需要假设更强的 $L^\infty$ 或高阶正则性。但它并未证明每条极值序列都靠近此族，亦没有因此证明复相位的全局分类；这两个是需要额外论证的问题。

## 习题

<div data-mb-exercise="ch131-ex01">

利用卷积密度、近似恒等和逆弦长核的可积性证明第1节三个卷积恒等式，并说明推广至 $L^2$ 的依据。

</div>

<div data-mb-exercise="ch131-ex02">

将锐亏损展开至二次，计算全部实部与虚部球谐模式的谱系数，确定零空间及严格谱隙。

</div>

<div data-mb-exercise="ch131-ex03">

证明 $L^2$ 扰动下三次、四次余项的一致估计，并得到切空间正交方向的局部强下界。

</div>

<div data-mb-exercise="ch131-ex04">

构造五个实调参方程，计算参数 Jacobian，利用隐函数定理消除复常数倍和线性相位的切空间方向。

</div>

<div data-mb-exercise="ch131-ex05">

证明局部相位族稳定性及其在任意非零平面波极值附近的尺度推广，解释与全局相位分类的区别。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
