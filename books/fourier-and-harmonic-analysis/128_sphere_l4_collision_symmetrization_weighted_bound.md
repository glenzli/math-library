# 第一百二十八章 二维球面四次延拓的碰撞测度、反极点对称化与带权估计

第125章建立球面 Tomas–Stein 端点，但没有求最优常数。对 $\mathbb R^3$ 中的单位球面 $S^2$，临界端点恰是 $L^2(S^2)\to L^4(\mathbb R^3)$。球面两次卷积不再像抛物面一样具有常数密度，而在合成频率趋零处出现奇性。本章将这个问题化为四点碰撞测度，证明反极点对称化及一个消去奇性的新带权上界；下一章用距离核的负型性质完成锐常数计算。

## 128.1 球面卷积的精确密度及条件圆

令 $\sigma$ 为单位球面的通常面积测度（总质量 $4\pi$），采用延拓规范

$$
Ef(x)=\int_{S^2}e^{ix\cdot\omega}f(\omega)d\sigma(\omega).
$$

先考虑两点加法映射 $(\omega_1,\omega_2)\mapsto\zeta=\omega_1+\omega_2$。若 $r=|\zeta|\in(0,2)$，设 $\widehat\zeta=\zeta/r$，则两个单位长度约束给

$$
\omega_1=\frac{\zeta}{2}+\sqrt{1-r^2/4}\,v,\qquad
\omega_2=\frac{\zeta}{2}-\sqrt{1-r^2/4}\,v,
\quad v\perp\zeta,\quad |v|=1 .
$$

所以有一个条件圆，定义 $P_\zeta$ 为这两个有序点的圆上均匀概率（把 $v$ 取在垂直于 $\zeta$ 的单位圆上等角度平均）。下面说明球面面积乘积推前的密度及该条件概率为何正是均匀。

固定 $\omega_1$，令 $t=\omega_1\cdot\omega_2$，球面面积的极坐标给 $t$ 的面积密度 $2\pi\,dt$，$-1<t<1$。又 $r^2=2+2t$，所以 $dt=r\,dr$，再对 $\omega_1$ 积分得两点和半径的质量 $8\pi^2r\,dr$。对每个固定 $r$，旋转群 $SO(3)$ 在具有该半径的有序对轨道上传递，且面积乘积在共同旋转下不变。因此可以先对任何连续测试取 $SO(3)$ 上的归一 Haar 平均，再按半径积分；在该轨道上，均匀群平均正是“方向 $\widehat\zeta$ 均匀、随后条件圆等角度”的分布。具体地，$\widehat\zeta$ 的推前为球面均匀概率，固定方向的稳定子群在其垂直圆上作全部旋转，给出唯一等角度概率。此论证亦可看成对 Haar 平均的两步分解，不假设原测试只依赖半径。

由于三维体积元为 $r^2dr\,d\sigma(\widehat\zeta)$，两点加法密度是

$$
\boxed{C(\zeta)=(\sigma*\sigma)(\zeta)=\frac{2\pi}{|\zeta|}
1_{\{0<|\zeta|<2\}}.}
$$

边界 $r=0,2$ 均不带质量，因为对应两点内积的端点是零面积集合。对任意有界可测函数 $f_1,f_2$，同一分解给带权卷积密度

$$
(f_1\sigma*f_2\sigma)(\zeta)=
C(\zeta)\int f_1(\omega_1)f_2(\omega_2)\,dP_\zeta .
$$

以上公式先由连续测试及 Haar 平均得到，再由有限测度的唯一性及可测函数逼近推广。注意 $C\in L^1\cap L^2(\mathbb R^3)$，特别 $\int C^2=4\pi^2\cdot4\pi\int_0^2 dr=32\pi^3$。

## 128.2 四点碰撞测度及完全置换对称性

定义 $S^2$ 的四次积上的正有限测度 $\mathscr C$：对 $0<|\zeta|<2$，第一对按 $P_\zeta$ 取点，第二对按 $P_{-\zeta}$ 独立取点，然后在 $\zeta$ 上按密度 $C(\zeta)^2\,d\zeta$ 积分。即

$$
\int H\,d\mathscr C=
\int_{\mathbb R^3}C(\zeta)^2
\int H(\omega_1,\omega_2,\omega_3,\omega_4)
\,dP_\zeta(\omega_1,\omega_2)\,dP_{-\zeta}(\omega_3,\omega_4)\,d\zeta .
$$

它支撑于 $\omega_1+\omega_2+\omega_3+\omega_4=0$ 的四点配置，质量为 $32\pi^3$。形式上可将它理解为球面四次积中由 Dirac 约束 $\delta(\omega_1+\cdots+\omega_4)$ 产生的测度，但这里已通过有限积分严格定义，不能把 Dirac 符号当成普通点态函数。

虽然定义先配对了 $(1,2)$ 与 $(3,4)$，实际上 $\mathscr C$ 对四个点的任何置换都不变。证明：取非负径向平滑近似恒等 $\rho_\epsilon$ 于 $\mathbb R^3$，考虑有限测度

$$
d\mathscr C_\epsilon
=\rho_\epsilon(\omega_1+\omega_2+\omega_3+\omega_4)\prod_{j=1}^4d\sigma(\omega_j).
$$

它显然完全置换不变。对于乘积测试 $H=\prod_i f_i(\omega_i)$（$f_i$ 连续有界），使用第1节两对卷积密度 $G_{12},G_{34}$，

$$
\int H\,d\mathscr C_\epsilon
=\int G_{12}(\zeta)(G_{34}*\rho_\epsilon)(-\zeta)\,d\zeta .
$$

这里 $\rho_\epsilon$ 偶函数。每个 $G$ 被常数倍 $C$ 控制，因此在 $L^2$ 中，且 $G_{34}*\rho_\epsilon\to G_{34}$ 在 $L^2$ 中。用 Cauchy–Schwarz 传递极限，所得 $\int G_{12}(\zeta)G_{34}(-\zeta)d\zeta$ 恰为 $\int H\,d\mathscr C$。同样的积分上界给 $\mathscr C_\epsilon$ 总质量不超过 $\|C\|_2^2$。连续乘积测试的有限线性组合在紧的四次积的连续函数空间一致稠密（Stone–Weierstrass），因而上述极限对全部连续测试成立。由置换不变性传到极限，得到 $\mathscr C$ 的完全对称。这种处理将奇异碰撞约束严谨化，而不需对分歧点直接操作 Dirac 积分。

由原定义还可看出 $\mathscr C$ 在共同球面旋转下不变，故其任一单坐标边缘是总质量 $32\pi^3$ 乘球面均匀概率，也即 $8\pi^2\sigma$。尤其任一单坐标的零面积例外集在碰撞测度下也是零测集。

## 128.3 反极点对称化

由 Plancherel，先对有界复球面函数，卷积密度 $f\sigma*f\sigma$ 属于 $L^2$，且

$$
\|Ef\|_4^4=(2\pi)^3J(f),\qquad
J(f)=\|f\sigma*f\sigma\|_2^2.
$$

对密度的圆平均使用三角不等式，得到 $J(f)\le J(|f|)$，所以先考虑非负实函数。利用碰撞测度，有

$$
J(f)=\int f(\omega_1)f(\omega_2)f(-\omega_3)f(-\omega_4)d\mathscr C .
$$

这是因为将第二对同时取负，使其和从 $\zeta$ 变成 $-\zeta$，条件圆均匀概率保持相应关系。定义反极点对称函数

$$
f_\star(\omega)=\sqrt{\frac{f(\omega)^2+f(-\omega)^2}{2}} .
$$

它非负偶且保持 $L^2(\sigma)$ 范数。欲证 $J(f)\le J(f_\star)$，不能仅靠 $\|f\|_2$ 保持，需证明一个四因子代数不等式。

给定任意 $a_i,b_i\ge0$（$1\le i\le4$），有

$$
\frac16\sum_{\substack{S\subset\{1,2,3,4\}\\|S|=2}}
\prod_{i\in S}a_i\prod_{i\notin S}b_i
\le\prod_{i=1}^4\sqrt{(a_i^2+b_i^2)/2}.
$$

若任一对同时为零，两边皆零。否则先将每一对归一成 $a_i^2+b_i^2=1$。六项和等于

$$
a_1a_2b_3b_4+b_1b_2a_3a_4
+(a_1b_2+b_1a_2)(a_3b_4+b_3a_4).
$$

由三维向量 Cauchy–Schwarz，其值至多两个向量的范数乘积；第一向量范数平方为 $a_1^2a_2^2+b_1^2b_2^2+(a_1b_2+b_1a_2)^2=1+2a_1b_1a_2b_2\le3/2$，第二向量同样不超过 $3/2$。因此六项和至多 $3/2$，除以六为 $1/4$，正好等于归一后的右端。还可读出等号必要条件：在四对均非零的情况下，两个范数上界须全部取等，故归一后每个 $a_i=b_i=1/\sqrt2$，即原每对 $a_i=b_i$。

将 $a_i=f(\omega_i),b_i=f(-\omega_i)$ 代入。由碰撞测度的完全对称性，$J(f)$ 可写为上述六个乘积在 $\mathscr C$ 上的平均积分。故逐点不等式给

$$
\boxed{J(f)\le J(f_\star).}
$$

这是反极点对称化的实质；它说明为求尖锐上界，只需处理非负偶函数。若 $f_\star$ 几乎处处为严格正的常数且上述等号成立，则由等号条件以及碰撞边缘与 $\sigma$ 成正比，$f(\omega)=f(-\omega)$ 几乎处处。这个更强的等号观察将在下一章用于极值的模分类。

## 128.4 消除低频奇性的碰撞恒等式

现在令 $f$ 非负偶。则 $J(f)=\int\prod_i f(\omega_i)d\mathscr C$。在碰撞约束 $\sum_i\omega_i=0$ 上且各点长度一，有精确代数恒等式

$$
|\omega_1+\omega_2|^2+|\omega_1+\omega_3|^2+
|\omega_1+\omega_4|^2
=6+2\omega_1\cdot(-\omega_1)=4 .
$$

由于乘积 $\prod_i f(\omega_i)$ 对置换不变、测度也对置换不变，三个加权积分相等。故

$$
J(f)=\frac34\int|\omega_1+\omega_2|^2
\prod_i f(\omega_i)d\mathscr C
=\frac34\int_{\mathbb R^3}|\zeta|^2
|(f\sigma*f\sigma)(\zeta)|^2d\zeta.
$$

最后一步利用 $f$ 是偶实函数，两个条件圆的平均完全相同。这个恒等式提供了恰当的 $|\zeta|^2$ 权，能够消掉原本卷积密度中的 $1/|\zeta|$ 奇性，而其常数精确来自四点碰撞代数。

## 128.5 带权 Cauchy–Schwarz 与距离核

在条件圆概率上用 Cauchy–Schwarz，

$$
|(f\sigma*f\sigma)(\zeta)|^2
\le C(\zeta)(f^2\sigma*f^2\sigma)(\zeta),
$$

因为左边为 $C(\zeta)^2$ 乘平均的平方，右边为 $C(\zeta)^2$ 乘平方平均。将这个估计带入第4节并用 $|\zeta|^2 C(\zeta)=2\pi|\zeta|$ 在允许区域成立，得到

$$
\begin{aligned}
J(f)&\le\frac{3\pi}{2}\int_{\mathbb R^3}|\zeta|
(f^2\sigma*f^2\sigma)(\zeta)d\zeta\\
&=\frac{3\pi}{2}\iint_{S^2\times S^2}
|\omega+\eta|f(\omega)^2 f(\eta)^2\,d\sigma(\omega)d\sigma(\eta).
\end{aligned}
$$

由于 $f$ 偶，令 $\eta\mapsto-\eta$，可把距离核写成 $|\omega-\eta|$。于是

$$
\boxed{J(f)\le \frac{3\pi}{2}
\iint |\omega-\eta| f(\omega)^2 f(\eta)^2\,d\sigma(\omega)d\sigma(\eta).}
$$

对有界偶函数以上每步均已严格得到。对于一般非负偶 $L^2$ 函数，用偶的有界截断 $f_n=\min(f,n)$ 单调逼近；$f_n\to f$ 在 $L^2$，第125章的球面端点估计保证 $Ef_n\to Ef$ 在 $L^4$。右侧也由非负单调收敛或有界距离核和 $f_n^2\to f^2$ 在 $L^1$ 中的收敛传递。第3节一般复输入的 $\|Ef\|_4\le\|E(|f|_\star)\|_4$ 同样从有界截断传递，因为 $|f|_\star$ 的归一 Euclidean 二元范数对每个点 Lipschitz，并保持 $L^2$ 中的截断收敛。

粗略地用 $|\omega-\eta|\le2$ 已能得到端点有界性，但是无法得到尖锐常数。下一章将证明均匀球面分布使这个距离二次型达到最大值，并且等号条件刚性；这使上述所有步骤组合成精确最优不等式。

## 习题

<div data-mb-exercise="ch128-ex01">

从固定一个球面点的极坐标及旋转对称性求两点和的半径、体积密度与条件圆。

</div>

<div data-mb-exercise="ch128-ex02">

构造四点碰撞有限测度，利用平滑近似恒等和 $L^2$ 卷积密度证明其全置换对称性，并求单坐标边缘。

</div>

<div data-mb-exercise="ch128-ex03">

证明四对非负数的六项平均不等式及其非退化等号条件，并推出反极点对称化。

</div>

<div data-mb-exercise="ch128-ex04">

证明碰撞配置中的三项距离平方恒等式，由此推出非负偶函数的加权四次卷积恒等式。

</div>

<div data-mb-exercise="ch128-ex05">

利用条件圆 Cauchy–Schwarz 得到带距离核的四次延拓上界，并说明如何推广至一般 $L^2$ 输入。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
