# 第二章　扩散速率不同时，怎样得到共同的平衡

反应让沿水团移动的两种示踪状态逐渐达到固定的比例，却不会自己抹平浓度凸起。若允许各状态经过分子运动扩散，浓度的空间峰值可以真正减小。两个扩散速率不一样时，上一章用的总浓度与反应失衡量不再各自满足一个独立方程。我们需要一笔同时记下反应和扩散的平方账，说明哪一些方向在衰减，以及哪一个常量不得衰减。

## 各态各扩散，怎样保持正性

沿用长度 $L>0$ 的周期水槽、常值速度 $U$ 与反应常数 $\alpha,\beta>0$。设两状态扩散系数 $D_a,D_b>0$，单位为平方米每秒，不要求它们相等。对足够光滑的实值浓度，采用
$$
\begin{aligned}
a_t+Ua_x&=D_a a_{xx}-d,\\
b_t+Ub_x&=D_b b_{xx}+d,\qquad d=\alpha a-\beta b.
\end{aligned}
$$
这依旧是给定水流中的稀释示踪物模型，不把浓度当成水温或水的主体密度。将两方程相加，得到
$$
s_t+Us_x=(D_a a+D_b b)_{xx}.
$$
如果 $D_a=D_b=D$，右侧便是 $D s_{xx}$。但在一般情况下，写出关于 $s$ 的独立热方程并不正确。周期积分仍给出 $\int_0^L s(x,t)\,dx=\int_0^L s(x,0)\,dx$；右边二阶导数积分为零，平流项也为零。

以下将初值限制为实三角多项式，即有限多个 $e^{i\kappa_n x}$ 的线性组合，其中 $\kappa_n=2\pi n/L$，$n\in\mathbb Z$，$i^2=-1$，正负频系数互为共轭。则可以构造任意时间上的光滑周期解。因为常系数方程保持每个频率，对于第 $n$ 个频率的系数向量 $z_n=(\widehat a_n,\widehat b_n)^{\mathsf T}\in\mathbb C^2$，有
$$
\dot z_n=M_nz_n,\qquad
M_n=
\begin{pmatrix}
-D_a\kappa_n^2-\alpha&\beta\\
\alpha&-D_b\kappa_n^2-\beta
\end{pmatrix}-iU\kappa_n I_2.
$$
以矩阵幂级数定义 $e^{tM_n}=\sum_{j=0}^\infty t^jM_n^j/j!$，在任意有限时间区间上，幂级数与其逐项时间导数都由相应标量指数级数一致控制。逐项求导可得 $(e^{tM_n})'=M_ne^{tM_n}$、$e^{0M_n}=I_2$。于是 $z_n(t)=e^{tM_n}z_n(0)$ 是相应初值问题的解。$M_{-n}=\overline{M_n}$ 保持实值所需的共轭关系；把有限多个频率相加就是光滑周期解。零频给出上一章的常浓度反应方程。下面的能量式还会给出在全体光滑周期解中的唯一性，不需事先把其他候选解限制为三角多项式。

**命题 2.1（非负性）**　若 $a,b$ 是定义在任意闭有限时间区间 $[0,T]$ 上的周期解，连续地拥有一阶时间导数及二阶空间导数，且初始浓度非负，则它们在该区间也非负。

**证明。** 取常数 $\gamma>0$（每秒），对任意 $\varepsilon>0$，设
$$
a_\varepsilon=a+\varepsilon\beta e^{\gamma t},\qquad
b_\varepsilon=b+\varepsilon\alpha e^{\gamma t}
$$
（$\varepsilon$ 具有浓度乘时间的单位）。增加的向量满足 $\alpha(\varepsilon\beta e^{\gamma t})=\beta(\varepsilon\alpha e^{\gamma t})$，所以反应失衡量不变，且两个修改后方程分别比原方程多出严格正的常数空间源项 $\gamma\varepsilon\beta e^{\gamma t},\gamma\varepsilon\alpha e^{\gamma t}$。

假设修改后的浓度之一在某时刻非正。二者最初严格正，时空连续性及圆环的紧性保证存在最早接触零的时刻 $t_*>0$，此时两种浓度皆处处非负，某个分量在一点为零。若这个分量为 $a_\varepsilon$，则其空间一阶导数为零、二阶导数非负；由左侧的正值趋向零，该点的时间导数非正。但方程右边此时的扩散项非负、反应项 $\beta b_\varepsilon$ 非负，额外源项严格正，故时间导数严格正，矛盾。若分量为 $b_\varepsilon$，反应项为 $\alpha a_\varepsilon$，以相同论证也矛盾。所以两修改量始终正。令任意 $\varepsilon\downarrow0$，得到原浓度非负。

本证明对两个扩散速率的等同与否没有要求。正性利用的是反应矩阵的非对角项非负和扩散系数为正，而不是要求每个模式的系数都为正；非负函数的 Fourier 系数本来就不必非负。

## 构造不会被空间平均污染的耗散量

记
$$
\overline s=\frac1L\int_0^L(a(x,0)+b(x,0))\,dx,\qquad
a_*=\frac{\beta}{\lambda}\overline s,\qquad
b_*=\frac{\alpha}{\lambda}\overline s.
$$
这是一对常数，具有总平均浓度 $\overline s$ 与零反应失衡量。令 $A=a-a_*$、$B=b-b_*$，则 $A,B$ 满足同一线性系统，且 $\int_0^L(A+B)=0$。定义
$$
\mathcal E(t)=\frac12\int_0^L(\alpha A^2+\beta B^2)\,dx .
$$

**命题 2.2（加权耗散恒等式）**　任何上述光滑周期解满足
$$
\mathcal E'(t)
=-\int_0^L\left(\alpha D_a A_x^2+\beta D_b B_x^2+
(\alpha A-\beta B)^2\right)\,dx.
$$

**证明。** 将两个偏差方程分别乘 $\alpha A,\beta B$ 后在圆环上积分。平流项为两个周期全导数积分，均为零；扩散项分部积分得到负的梯度平方，端点项因周期性消失；两个反应项相加得到负的失衡平方。这给出所列式。

对同一初值的任意两个光滑周期解作差，差解有零总平均，故 $a_*=b_*=0$；其初始 $\mathcal E=0$，并保持非负且不增。正权重和空间连续性迫使两差分量处处为零。因此前面构造的有限模态解在所有上述光滑周期解中唯一。

**定理 2.3（平衡的指数趋近）**　对于有限三角多项式初值，令 $D_{\min}=\min(D_a,D_b)$，$q_1=2\pi/L$，并置
$$
\eta=\min\{D_{\min}q_1^2,\lambda\}>0 .
$$
则全部时刻 $t\ge0$ 满足
$$
\mathcal E(t)\le e^{-2\eta t}\mathcal E(0).
$$
该指数控制的是加权平方积分，未声称它总是精确的最优衰减率。

**证明。** 将 $A=A^{\rm av}+A^0$，其中 $A^{\rm av}=(1/L)\int A$ 而 $A^0$ 的均值为零；$B$ 同样分解。均值分量满足 $B^{\rm av}=-A^{\rm av}$。故它对能量的贡献为 $\mathcal E^{\rm av}=L\lambda(A^{\rm av})^2/2$，反应失衡的均值贡献为 $L\lambda^2(A^{\rm av})^2=2\lambda\mathcal E^{\rm av}$。

对任意零均值实三角多项式 $f=\sum_{n\ne0}c_n e^{i\kappa_n x}$，周期正交性 $\int_0^L e^{i(\kappa_n-\kappa_m)x}\,dx=L$（$n=m$）或零（$n\ne m$）给出
$$
\int_0^L f_x^2\,dx=L\sum_{n\ne0}\kappa_n^2|c_n|^2
\ge q_1^2\int_0^L f^2\,dx.
$$
将此式用于 $A^0,B^0$，扩散耗散至少等于 $2D_{\min}q_1^2\mathcal E^0$，其中 $\mathcal E^0$ 是零均值能量。空间平均与偏差在积分中正交，反应平方也分解成均值和非负偏差两项。结合命题 2.2 可得
$$
\mathcal E'\le-2\lambda\mathcal E^{\rm av}
-2D_{\min}q_1^2\mathcal E^0\le-2\eta\mathcal E.
$$
于是 $(e^{2\eta t}\mathcal E(t))'\le0$，从零时刻积分即得不等式。

例如取常值 $U=0$，$L=2\pi$ 米，$\alpha=\beta=1$ 每秒、$D_a=1,D_b=2$ 平方米每秒。用浓度初值 $a=2+\cos x,b=2$（空间余弦取数值坐标），则 $a_*=b_*=2$，$\mathcal E(0)=\pi/2$，估计 $\eta=1$ 每秒给 $\mathcal E(t)\le (\pi/2)e^{-2t}$。第一时间导数由命题 2.2 给 $-\int_0^{2\pi}(\sin^2x+\cos^2x)\,dx=-2\pi$。因此实际初始下降比上述统一估计允许的下降更快。这个例子未要求两个扩散速率一样。

## 习题

<div data-mb-exercise="reactive-tracer-02-common">

**2.1** 在 $D_a=D_b=D>0$ 的情况下，导出 $s$ 和 $d$ 的两个独立方程。设 $L=2\pi$、$U=0$、$\alpha=\beta=1$，且 $D=1$（按 SI 单位取数值）。对 $a_0=1+\cos x,b_0=1-\cos x$ 求两浓度的显式公式。

</div>

<div data-mb-exercise="reactive-tracer-02-mean">

**2.2** 证明对于不同扩散系数，只要给定两态的初始空间平均，两个时刻平均浓度仍完全由第一章的常值反应方程决定。取初始平均 $(4,0)$、$\alpha=3,\beta=1$，求平衡平均。

</div>

<div data-mb-exercise="reactive-tracer-02-mode">

**2.3** 取 $L=2\pi,U=0,\alpha=\beta=1,D_a=1,D_b=2$。写出 $n=1$ 的系数矩阵，求其两个实特征值，并将能量估计对应的振幅衰减率与实际较慢特征模态比较。各参数按 SI 单位取数值。

</div>

<div data-mb-exercise="reactive-tracer-02-initial-energy">

**2.4** 设 $L=2\pi,U=0,\alpha=2,\beta=1,D_a=1,D_b=3$，初值 $a_0=1+\cos x,b_0=2$。求平衡常量、$\mathcal E(0)$、$\mathcal E'(0)$ 以及定理 2.3 中的 $\eta$（取 SI 单位的数值）。

</div>

<div data-mb-exercise="reactive-tracer-02-moving-frame">

**2.5** 设有一个 $U=0$ 的光滑周期解 $(\tilde a,\tilde b)$。证明给定恒定 $U$ 后，同一初值的解由 $(\tilde a(x-Ut,t),\tilde b(x-Ut,t))$ 给出（在该解存在的时间区间上）。解释为什么能量估计没有依赖 $U$。

</div>
