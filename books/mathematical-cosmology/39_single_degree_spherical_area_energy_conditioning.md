# 第三十九章　单一球谐角阶的幅度波动与超阈面积，怎样从同一个随机能量中分离

在上一章，整条阈值面积曲线的加权积分等于场能量的涨落。如果场只含一个角阶，它的全部系数形成一个有限维标准 Gaussian 向量，随机能量就恰是这个向量长度的平方。我们可以先固定能量，再计算面积的条件期望；进一步比较原来的 Gaussian 标准化与按每张图实际能量归一化。以下仅研究有限维各向同性球谐的数学模型，未将结论外推到遮罩、非高斯或多阶混合数据。

## 39.1　系数向量的长度与场能量

限制为单一角阶 $\ell\ge1$，记 $d=2\ell+1$。在单位球面用原来的实正交球谐基 $Y_{\ell m}$（正交内积取总面积 $4\pi$ 的 $d\sigma$），标准化场可写为
$$
 Z(n)=\sum_{m=-\ell}^{\ell}G_m e_m(n)=G\cdot e(n),
 \qquad e_m(n)=\sqrt{\frac{4\pi}{d}}Y_{\ell m}(n),
 \tag{39.1}
$$
其中 $G_m$ 独立标准正态。球谐加法公式给 $\|e(n)\|_{\mathbb R^d}=1$；相对于 $d\mu=d\sigma/(4\pi)$，有 $\int e_i e_jd\mu=\delta_{ij}/d$。所以 $Z(n)$ 在单点标准正态，且
$$
 R=\|G\|,\qquad S=R^2,\qquad
 \int Z^2d\mu=\frac{S}{d},\qquad B_2=\frac{S}{d}-1 .
 \tag{39.2}
$$
$S$ 服从自由度 $d$ 的 $\chi^2$ 分布，均值 $d$、方差 $2d$（由独立平方正态直接相加）。特别地 $\operatorname{Var}(B_2)=2/d$，吻合 (37.6) 中 $\operatorname{Var}(B_2)=2!b_2$、$b_2=1/d$。

**引理 39.1（能量与系数方向的分离）。** 以概率一 $R>0$，且 $G=RU$，其中 $U$ 在 $S^{d-1}$ 均匀，独立于 $R$。

**证明。** 标准 Gaussian 密度为 $(2\pi)^{-d/2}e^{-\|g\|^2/2}$，在欧氏球坐标中乘上 Jacobian $r^{d-1}$ 后，角度部分恰是球面均匀测度，径向部分只含 $r$。该分解给所述独立性；原点为 Lebesgue 零测集。证毕。

这不是说球谐场 $Z(n)$ 在真实方向 $n$ 上相互独立；$U$ 是系数空间的均匀方向，物理球面上仍沿固定的嵌入 $e(n)$ 取内积。

## 39.2　固定能量后的面积均值

记 $V=U\cdot e$，其中 $e$ 为任意固定单位向量。由 $U$ 的旋转不变性，$V$ 的分布与 $e$ 无关。在 $d\ge3$ 时，它有密度
$$
 f_d(v)=\frac{\Gamma(d/2)}{\sqrt\pi\,\Gamma((d-1)/2)}
              (1-v^2)^{(d-3)/2},\qquad -1<v<1 .
 \tag{39.3}
$$
为推导这个公式，球极角 $\theta$ 相对于轴 $e$ 的面积元正比于 $\sin^{d-2}\theta\,d\theta$，令 $v=\cos\theta$ 则 $\sin^{d-2}\theta\,d\theta$ 变成 $(1-v^2)^{(d-3)/2}|dv|$。总积分为 Beta 积分 $\mathrm B(1/2,(d-1)/2)=\sqrt\pi\,\Gamma((d-1)/2)/\Gamma(d/2)$，给出归一常数。定义 $Q_d(t)=\int_t^1 f_d(v)dv$ 当 $-1<t<1$，其余取 $Q_d(t)=1$ 当 $t\le-1$、$Q_d(t)=0$ 当 $t\ge1$。

**定理 39.2（单角阶超阈面积的径向条件期望）。** 对任意固定阈值 $a$，
$$
 \mathbb E[A_a\mid R]=Q_d(a/R).
 \tag{39.4}
$$
由全方差公式，
$$
 \operatorname{Var}(A_a)
 =\operatorname{Var}\big(Q_d(a/R)\big)
   +\mathbb E\big[\operatorname{Var}(A_a\mid R)\big].
 \tag{39.5}
$$

**证明。** 条件于 $R=r>0$，$U$ 仍为独立均匀方向，因而每个 $Z(n)=rU\cdot e(n)$ 有相同的边际尾概率 $Q_d(a/r)$。把该概率关于归一化球面面积积分即为条件期望（可直接对 $U$ 与 $n$ 的联合积分应用 Fubini）。然后使用条件期望的正交分解 $A_a-\mathbb E A_a=(A_a-\mathbb E[A_a\mid R])+(\mathbb E[A_a\mid R]-\mathbb E A_a)$，两项互不相关，得 (39.5)。证毕。

当 $a=0$，有 $Q_d(0)=1/2$，能量对零阈值的条件均值无影响；全部可能的零阈值涨落属于固定能量时的方向波动。对 $a>0$，当 $R\le a$ 时 $|Z(n)|\le R\le a$，所以 $A_a=0$；当 $R>a$ 时条件均值严格正，随着半径增大趋于 $1/2$。对 $a<0$ 则由 $Q_d(-t)=1-Q_d(t)$ 得相反关系。

**例题 39.3（单一一阶场）。** $\ell=1$ 时 $d=3$，可以取 $e(n)$ 为旋转后的 $n$，因此对于固定非零 $G$，$Z(n)=G\cdot n$（经该确定旋转重标记球面）。均匀球面点在轴方向的坐标服从 $[-1,1]$ 上均匀分布。这里整个 $A_a$ 只依赖 $R$，且
$$
 A_a=Q_3(a/R)=
 \begin{cases}
  0,&a/R\ge1,\\
  (1-a/R)/2,&-1<a/R<1,\\
  1,&a/R\le-1 .
 \end{cases}
 \tag{39.6}
$$
这由真实球面上的球冠面积直接得到，而 (39.3) 在 $d=3$ 确实给 $f_3=1/2$。对更高 $\ell$，$n\mapsto e(n)$ 的像一般不遍历整个系数方向球，因此 (39.4) 只是条件期望，不自动等于逐样本面积。

## 39.3　第二和第四径向多项式的方差下界

记 $T_1=S-d$，以及二次于 $S$ 的中心化多项式 $T_2=S^2-2(d+2)S+d(d+2)$。它们是 $R$ 的函数。利用 $\chi_d^2$ 的矩公式
$$
 \mathbb E S^j=d(d+2)\cdots(d+2j-2)\qquad(j\ge1)
$$
（由 Gamma 密度积分得出），直接代 $j=1,2,3,4$ 可得
$$
 \mathbb ET_1=\mathbb ET_2=\mathbb ET_1T_2=0,\qquad
 \mathbb ET_1^2=2d,\qquad
 \mathbb ET_2^2=8d(d+2).
 \tag{39.7}
$$

**命题 39.4（面积与径向正交投影）。** 对中心化面积 $X_a=A_a-Q(a)$，
$$
 \mathbb E[X_aT_1]=a\varphi(a),\qquad
 \mathbb E[X_aT_2]=\mathrm H_3(a)\varphi(a).
 \tag{39.8}
$$
从而
$$
 \operatorname{Var}(A_a)\ \ge\
 \operatorname{Var}\big(Q_d(a/R)\big)\ \ge\
 \varphi(a)^2\left(\frac{a^2}{2d}
                   +\frac{(a^3-3a)^2}{8d(d+2)}\right).
 \tag{39.9}
$$

**证明。** 对固定 $n$，沿 $e(n)$ 正交分解 $G=ze(n)+G_\perp$，其中 $z=Z(n)$ 标准正态、与 $G_\perp$ 独立。$S=z^2+W$，$W=\|G_\perp\|^2$ 为独立 $\chi_{d-1}^2$。代入 $\mathbb EW=d-1$、$\mathbb EW^2=(d-1)(d+1)$ 得
$$
 \mathbb E[T_1\mid z]=z^2-1=\mathrm H_2(z),
 \qquad
 \mathbb E[T_2\mid z]=z^4-6z^2+3=\mathrm H_4(z).
$$
由于 $\mathbb ET_j=0$，对超阈指示变量乘这两个多项式的期望分别为
$\int_a^\infty\mathrm H_2(z)\varphi(z)dz$ 和
$\int_a^\infty\mathrm H_4(z)\varphi(z)dz$；用第三十七章 Hermite 与 Gaussian 密度的导数关系给 $a\varphi(a)$ 与 $\mathrm H_3(a)\varphi(a)$。该计算与 $n$ 无关，关于 $d\mu$ 再积分即得 (39.8)。

(39.5) 给第一条不等式。对中心化条件均值 $Q_d(a/R)-Q(a)$，因 $T_1,T_2$ 都是 $R$ 的函数，与二者的内积仍为 (39.8)。在 $L^2$ 中对这两个正交向量投影，投影平方范数为其两个内积平方分别除以相应平方范数，再相加。利用 (39.7) 和 $\mathrm H_3(a)=a^3-3a$，即得第二条不等式。证毕。

第一项与第三十七章单角阶模型的第二 Hermite 方差贡献完全一致。第二项是从四阶径向多项式得到的额外下界，不应将它总是等同于完整四阶方差。对于 $a\ne0$，(39.9) 的第二条不等式实际上严格：若等号，则以 $S$ 为自变量的条件均值 $Q_d(a/\sqrt S)$ 几乎处处是次数至多二的多项式；它在 $0<S<a^2$ 为常数，而在 $S>a^2$ 非常数。由于 $\chi_d^2$ 在 $(0,\infty)$ 各处密度均正，这与多项式在一个区间恒为常数就必处处为常数矛盾。

## 39.4　按每张图的实际能量归一化

样本自身的均方根为 $\sqrt{\int Z^2d\mu}=R/\sqrt d$。按该量重标定得到场
$$
 \widetilde Z(n)=\frac{\sqrt d}{R}Z(n)=\sqrt d\,U\cdot e(n).
$$
于是 $\int\widetilde Z^2d\mu=1$ 逐样本成立，不再有径向能量涨落。定义 $\widetilde A_a=\int{\bf1}_{\widetilde Z(n)>a}d\mu$，则

**推论 39.5（固定能量的面积平均）。**
$$
 \mathbb E\widetilde A_a=Q_d(a/\sqrt d).
 \tag{39.10}
$$

**证明。** 对固定 $n$，$\widetilde Z(n)$ 分布为 $\sqrt d\,V$，其中 $V$ 密度见 (39.3)。故它超过 $a$ 的概率为 $Q_d(a/\sqrt d)$；对球面面积求平均并交换积分与期望即可。证毕。

尤其 $\widetilde Z$ 的点值被 $\sqrt d$ 严格上界控制（允许等号），不再是标准 Gaussian；所以不能在固定能量场上直接使用 Gaussian Hermite 协方差公式 (38.1)。但 $d$ 趋于无穷时，$\sqrt d\,V$ 的分布趋于标准正态：可将它写成 $G_1/\sqrt{d^{-1}\sum_{j=1}^dG_j^2}$，分母依大数定律趋一，Slutsky 定理给分布收敛。因此对于固定 $a$，由标准正态分布连续性，$Q_d(a/\sqrt d)\to Q(a)$。这只证明单点尾概率与平均面积的极限，不证明随机面积的所有联合涨落已经与 Gaussian 场相同。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对 $\ell=2$ 写出 $d$、样本能量 (39.2) 的均值方差以及 $\operatorname{Var}(B_2)$。与第三十七章的单角阶式核对。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 当 $\ell=2$、$d=5$ 时直接化简密度 $f_5$，求 $0<a<r$ 时条件面积均值 $Q_5(a/r)$。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对单一一阶场且 $a>0$，求 $A_a=0$ 的概率（用 $\chi_3^2$ 分布函数表示），说明 $A_a$ 在 $(0,1/2)$ 的概率密度如何由 $R$ 的密度换元求得。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 利用 $\chi_d^2$ 前四阶矩核对 $\mathbb ET_2=0$、$\mathbb ET_1T_2=0$ 及 $\operatorname{Var}(T_2)=8d(d+2)$。求 $a=1,d=5$ 时 (39.9) 中两个下界项的和。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对 $\ell=1$ 的场逐样本归一化，证明 $\widetilde A_a$ 不再随机，并计算 $a=1$ 时该面积；解释为什么 $\widetilde A_a$ 的平均值不能普遍直接写成 $Q(a)$。

</div>
