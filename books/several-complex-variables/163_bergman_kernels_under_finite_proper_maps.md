# 第一百六十三章　有限适当映射下的 Bergman 核变换

当一个域经双全纯映射变成另一个域时，其 Bergman 核存在熟知的 Jacobian 变换关系。而当全纯映射具有多个反函数分支时，单值逆函数不再存在，怎样改写这个关系？本章利用上一章的带次数体积公式，把像域上的函数等距嵌入原域的 Bergman 空间。它的伴随是沿每个反函数分支作带导数的求和；为证明求和确是全纯函数，先补充一个平方可积全纯函数跨解析超曲面延拓的工具。这将导出一个有限覆盖情形的核变换恒等式。

## 163.1　跨超曲面的平方可积延拓

**引理 163.1。** 设 $D\subset\mathbb C^n$ 为开域、$B\subset D$ 为闭真解析超曲面，$g$ 在 $D\setminus B$ 全纯且局部平方可积于 $D$（将其在 $B$ 上取零，局部平方积分有限），则 $g$ 唯一延拓为 $D$ 上的全纯函数。

**证明。** 对 $b\in B$，在局部取定义函数并作平移及复线性坐标变换，使该函数在最后一个变量方向上有有限阶。由 Weierstrass 预备定理，可在足够小的积圆盘中写成无零因子乘一个关于最后变量 $w$ 的首一多项式 $P(z',w)$。取半径 $\rho>0$ 和底变量小圆盘，使该多项式的所有根均在 $|w|<\rho/2$（在中心切片的根全为零，可由根的连续性或 Rouché 定理保证）。并在稍大邻域内围绕 $|w|=\rho$ 留一无根环带。

由 Fubini，对于几乎每个底变量 $z'$，函数 $w\mapsto g(z',w)$ 在除去有限根的圆盘上全纯且平方积分有限。对每个根 $w_0$，取相应的局部 Laurent 级数；如果存在某负次数 $-m$、$m\ge1$、系数非零，则沿小圆的角向平方平均至少含一项常数乘 $r^{-2m}$。对小半径积分 $\int_0^\epsilon r^{1-2m}dr$ 发散，矛盾。故每个根处的负次系数全为零，这些切片可以一元全纯延拓。

现在对所有底变量定义

$$
 \widetilde g(z',w)=\frac1{2\pi i}
         \int_{|\zeta|=\rho}\frac{g(z',\zeta)}{\zeta-w}\,d\zeta
                   \qquad (|w|<\rho).
\tag{163.1}
$$

积分曲线远离零集，故由在紧积分曲线附近的全纯性及 Cauchy 核，这个函数联合全纯（可局部在积分号内求各变量导数）。对几乎所有底变量，它由一元 Cauchy 公式等于原来的 $g$，在原定义域上二者便几乎处处相等；因为两边都连续，只要某点不等就将在开邻域内不等，产生正测度矛盾。故 (163.1) 在局部确是延拓。不同局部延拓在重叠中由稠密补集上的相等性一致，拼成全局全纯函数；唯一性同理由连续性成立。证毕。推广到更广的解析集或较弱可积指数需要重新核对切片条件，这里只用上述明确情形。

## 163.2　Jacobian 乘子的等距与伴随

设 $F:\Omega\to\Omega'$ 满足第 162 章三项假设，次数为 $d$，取两个域的无权 Bergman 空间 $A^2(\Omega)$、$A^2(\Omega')$（内积均对第一变量线性）。定义

$$
  U:A^2(\Omega')\to A^2(\Omega),\qquad
  Ug(x)=d^{-1/2}J_F(x)g(F(x)).
\tag{163.2}
$$

由 (162.2)，它确实是等距嵌入，故像为闭子空间。对于 $f\in A^2(\Omega)$，先在 $\Omega'_0$ 上利用任一局部逆分支系统 $G_1,\ldots,G_d$ 定义

$$
  V f(y)=d^{-1/2}\sum_{j=1}^d J_{G_j}(y) f(G_j(y)).
\tag{163.3}
$$

任一分支排列给同一个和，所以这是无分支区域上的全纯函数。由有限和的 Cauchy–Schwarz 不等式，

$$
 |Vf(y)|^2
 \le\sum_{F(x)=y}\frac{|f(x)|^2}{|J_F(x)|^2}.
$$

再利用 (162.2) 第一式，积分得到 $\int_{\Omega'_0}|Vf|^2\le\|f\|_\Omega^2$，所以由引理 163.1，$Vf$ 唯一全纯延拓到 $\Omega'$，且仍平方可积，范数不增加。若 $B$ 为空，无需这一步。

**定理 163.2。** 由 (163.3) 延拓的 $V$ 恰为 $U^*$，并满足 $VU=I$。

**证明。** 对 $g\in A^2(\Omega')$ 和 $f\in A^2(\Omega)$，两函数内积的积分绝对收敛，因为 $U$ 等距。通过 (162.2) 对每层代换，

$$
 \begin{aligned}
 \langle Ug,f\rangle_\Omega
 &=\frac1{\sqrt d}\int_{\Omega'_0}
   \sum_j J_F(G_j(y))\,g(y)\overline{f(G_j(y))}
                                  |J_{G_j}(y)|^2\,dV(y)\\
 &=\int_{\Omega'_0}g(y)\overline{
    \frac1{\sqrt d}\sum_j J_{G_j}(y) f(G_j(y))}\,dV(y)
 =\langle g,Vf\rangle_{\Omega'} .
 \end{aligned}
$$

在第二行使用 $J_F(G_j)J_{G_j}=1$。于是 $V=U^*$，而等距嵌入满足 $U^*U=I$，或者直接代入 (163.2)、(163.3) 得到 $d$ 个相同项后相消归一化因子。证毕。由此 $UU^*$ 为原域 Bergman 空间上向 $\operatorname{ran}U$ 的正交投影，但一般并非恒等。

## 163.3　有限分支覆盖的核变换

对 $x\in\Omega$，令 $K^\Omega_x=K_\Omega(\,\cdot\,,x)$。对任意 $g\in A^2(\Omega')$，再生性和 (163.2) 给

$$
 \langle g,U^*K^\Omega_x\rangle_{\Omega'}
 =d^{-1/2}J_F(x) g(F(x)).
$$

采用当前内积约定，对第二变量中的系数要取共轭，故

$$
 U^*K^\Omega_x
 =d^{-1/2}\overline{J_F(x)}K^{\Omega'}_{F(x)}.
\tag{163.4}
$$

将 (163.3) 用于上式并乘 $\sqrt d$，得到有限覆盖的 Bergman 核变换关系：

$$
 \sum_{j=1}^d J_{G_j}(y)K_\Omega(G_j(y),x)
 =\overline{J_F(x)}K_{\Omega'}(y,F(x))
       \qquad(x\in\Omega,\ y\in\Omega'_0).
\tag{163.5}
$$

左侧逆分支求和虽在分支值处没有逐项意义，但其总和由右侧延拓为全纯函数。不能从此推出各项分别延拓，因为 $J_{G_j}$ 本身可能在分支值附近趋于无穷。当 $d=1$、$F$ 双全纯时，令 $y=F(z)$、$G_1=F^{-1}$，乘以 $J_F(z)$ 即恢复

$$
 K_\Omega(z,x)=J_F(z)\overline{J_F(x)}
                          K_{\Omega'}(F(z),F(x)).
$$

当 $d>1$ 时，得到的投影子空间的再生核为

$$
 K_{\operatorname{ran}U}(z,x)
 =(UU^*K^\Omega_x)(z)
 =d^{-1}J_F(z)\overline{J_F(x)}
                        K_{\Omega'}(F(z),F(x)).
\tag{163.6}
$$

第一式因为对任意子空间函数的评价，在投影后的核向量上取内积与原核相同；第二式把 (163.4) 代入 (163.2)。因此双全纯情况下的简单乘积若直接用于多分支映射，会漏掉次数归一化和像空间限制。

## 163.4　圆盘幂映射的显式投影

在一元单位圆盘，取 $F(z)=z^m$。次数 $d=m$，$J_F=mz^{m-1}$，而当前无权 Bergman 核为

$$
  K_{\mathbb D}(z,x)=\frac1{\pi(1-z\bar x)^2}.
$$

圆盘标准单项式为 $e_k(z)=\sqrt{(k+1)/\pi}\,z^k$。由 (163.2)，

$$
 Ue_k(z)=\sqrt{\frac{m(k+1)}{\pi}}z^{mk+m-1}
        =e_{mk+m-1}(z).
$$

所以像空间正是那些 Taylor 指数满足 $\ell\equiv m-1\pmod m$ 的 Bergman 函数，像投影在其余单项式上为零。这是一个可直接检查的正交基陈述。相应的子空间核为

$$
 \begin{aligned}
 K_{\operatorname{ran}U}(z,x)
 &=\sum_{k\ge0}\frac{m(k+1)}{\pi}(z\bar x)^{mk+m-1}\\
 &=\frac{m(z\bar x)^{m-1}}{\pi(1-(z\bar x)^m)^2},
 \end{aligned}
\tag{163.7}
$$

和 (163.6) 完全一致。对于 $m=2$，像空间是全部奇函数。令 $s=z\bar x$，则

$$
  K_{\operatorname{ran}U}(z,x)
     =\frac{2s}{\pi(1-s^2)^2}
     =\frac12\big(K_{\mathbb D}(z,x)-K_{\mathbb D}(-z,x)\big).
$$

这显示了用全域核计算子空间投影的另一种方式。原域核在原点为正，而该子空间核在原点为零，正说明 Jacobian 在分支点消失是像子空间的真实性质，并非原域全部全纯函数在分支点消失。

## 习题

<div data-mb-exercise="ch163-ex01">

**练习 163.1。** 设一元全纯函数定义在穿孔圆盘上且平方可积。证明其 Laurent 展开没有负次项，特别解释简单极点为什么也被排除。

</div>

<div data-mb-exercise="ch163-ex02">

**练习 163.2。** 对本章有限覆盖 $F$，从 (162.2) 和 (163.2) 直接计算 $U$ 的范数，说明其像闭；用局部公式计算 $VU$。

</div>

<div data-mb-exercise="ch163-ex03">

**练习 163.3。** 在圆盘上令 $F(z)=z^3$。计算 $U^*e_\ell$ 对 $\ell=0,1,2,3,4,5$ 的具体值（$e_\ell$ 为圆盘标准正交基），说明为零和非零两类的规律。

</div>

<div data-mb-exercise="ch163-ex04">

**练习 163.4。** 对多圆盘上 $F(z)=(z_1^{m_1},\ldots,z_n^{m_n})$，求 $\operatorname{ran}U$ 的单项式指标及其闭式再生核。

</div>

<div data-mb-exercise="ch163-ex05">

**练习 163.5。** 对 $F(z)=z^2$，$y\in\mathbb D\setminus\{0\}$，任取 $\xi^2=y$，把两个局部逆分支的核求和 (163.5) 左侧用 $\xi$ 和 $\bar x$ 直接化简，核对右侧并求 $y\to0$ 的极限。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十三章)
