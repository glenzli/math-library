# 第二章　噪声的协方差怎样改变最优设置

若两个传感器的干扰强度加起来相同，仍可能一个主要沿横向抖动，另一个主要沿纵向抖动。把控制设定调到削弱横向干扰的位置，在两种情况下会收到完全不同的效果。噪声引发的二次响应还会使均值发生偏移，即使噪声本身平均为零。要比较设置，需要把噪声的方向和响应的曲率一起纳入平方损失。

## 2.1　线性与二次噪声响应的矩

设控制 $x$ 取自非空可行集 $\mathcal X\subseteq\mathbb R^p$。对每个固定 $x$，给定实数 $m_0(x)$、向量 $b(x)\in\mathbb R^q$ 和实对称矩阵 $H(x)\in\mathbb R^{q\times q}$，定义响应

$$
Y_x=m_0(x)+b(x)^{\mathsf T}Z+Z^{\mathsf T}H(x)Z .
$$

$Z$ 是运行噪声，取值于 $\mathbb R^q$，其分布不随 $x$ 改变。假设 $\mathbb E Z=0$、$\mathbb E\|Z\|^4<\infty$，记 $\Sigma=\mathbb E[ZZ^{\mathsf T}]$。矩阵 $H$ 的对称性是自然约定，因为反对称部分的二次型为零。给定目标 $\tau$，仍以 $R(x)=\mathbb E(Y_x-\tau)^2$ 作为损失。

**命题 2.1（任意中心化噪声的矩）。** 固定 $x$，简记 $b=b(x)$、$H=H(x)$。则

$$
\begin{aligned}
\mathbb E Y_x&=m_0(x)+\operatorname{tr}(H\Sigma),\\
\operatorname{Var}(Y_x)
&=b^{\mathsf T}\Sigma b
+2\mathbb E\!\left[(b^{\mathsf T}Z)(Z^{\mathsf T}HZ)\right]
+\mathbb E\!\left[(Z^{\mathsf T}HZ)^2\right]
-\bigl(\operatorname{tr}(H\Sigma)\bigr)^2 .
\end{aligned}
$$

**证明。** 线性项的期望为零，二次项的期望是 $\sum_{i,j} H_{ij}\mathbb E(Z_iZ_j)=\operatorname{tr}(H\Sigma)$。方差是响应减均值后的平方的期望。线性部分的平方期望为 $b^{\mathsf T}\Sigma b$，线性与中心化二次部分的交叉项期望是 $\mathbb E[(b^{\mathsf T}Z)(Z^{\mathsf T}HZ)]$，因为线性项期望为零。二次部分的方差是二次型的二阶矩减去其均值的平方。所用的至多四阶项均可积，由四阶矩假设及有限维线性、二次型的范数界得到。

若 $H=0$，两个矩完全由 $m_0,b,\Sigma$ 给出。若含二次型，三阶、四阶信息也可能进入风险。例如等权符号和标准正态都均值为零、方差为 $1$。响应 $Y=Z^2$ 在等权符号下恒等于 $1$，在正态下的离散则由四阶矩决定，下面直接计算这个差异。

## 2.2　高斯噪声把四阶项化成矩阵运算

取 $W=(W_1,\ldots,W_r)\in\mathbb R^r$，坐标为独立标准正态变量，且 $Z=BW$，其中 $B\in\mathbb R^{q\times r}$ 为已知矩阵。于是 $\Sigma=BB^{\mathsf T}$。允许 $B$ 秩不足，使噪声只能沿某个子空间变化。记 $A=B^{\mathsf T}HB$、$v=B^{\mathsf T}b$。

**定理 2.2（中心高斯二次响应的目标风险）。** 上述高斯模型满足

$$
\begin{aligned}
\mathbb E Y_x &= m_0(x)+\operatorname{tr}(H\Sigma),\\
\operatorname{Var}(Y_x)&=b^{\mathsf T}\Sigma b+2\operatorname{tr}(H\Sigma H\Sigma),\\
R(x)&=\bigl(m_0(x)-\tau+\operatorname{tr}A\bigr)^2
+\|v\|^2+2\|A\|_{\mathrm F}^2 .
\end{aligned}
$$

其中 $\|A\|_{\mathrm F}^2=\sum_{i,j}A_{ij}^2$。

**证明。** 标准正态密度 $\phi$ 满足 $\phi'(w)=-w\phi(w)$。由分部积分，$\int w^{2k}\phi(w)\,\mathrm dw=(2k-1)\int w^{2k-2}\phi(w)\,\mathrm dw$（$k=1,2$），省略的积分端点为 $\pm\infty$，边界项因正态密度的衰减而为零。所以 $\mathbb E W_i^2=1$、$\mathbb E W_i^4=3$。奇数阶矩为零，由密度的对称性可见。

对四个坐标的乘积，用独立性分组。当有某个下标出现奇数次时，期望为零。当恰有两对相同下标且两对不同，期望为 $1$。当四个下标都相同，期望为 $3$。用 Kronecker 符号 $\delta_{ij}$ 合写为

$$
\mathbb E W_iW_jW_kW_l=\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}.
$$

将这个式子代入 $\sum_{i,j,k,l}A_{ij}A_{kl}\mathbb E W_iW_jW_kW_l$。第一项给出 $(\operatorname{tr}A)^2$，后两项因 $A$ 对称都给出 $\sum_{i,j}A_{ij}^2$。故 $W^{\mathsf T}AW$ 的方差是 $2\|A\|_{\mathrm F}^2$。线性项 $v^{\mathsf T}W$ 的方差是 $\|v\|^2$。线性和二次项的乘积整体为奇函数，$W$ 与 $-W$ 同律，故二者的协方差为零。最终利用 $\|A\|_{\mathrm F}^2=\operatorname{tr}(A^2)=\operatorname{tr}(H\Sigma H\Sigma)$ 以及 $\|v\|^2=b^{\mathsf T}\Sigma b$，并将方差与平方偏离相加即得结论。

例如在单个标准正态噪声下，响应 $Y=Z^2$ 的方差为 $2$；在上一节的等权符号下则为 $0$。这两个噪声有同样的协方差，但方差公式中用到的四阶结构不同。使用高斯公式时，分布假设与输入的协方差都参与了结果。

## 2.3　边界设置与错定噪声方向

取一维控制 $x\in[0,1/4]$ 和标准正态噪声 $Z$，构造例子

$$
Y_x=\tau+x-1+xZ+xZ^2 .
$$

均值偏离是 $2x-1$，方差由定理 2.2 给出 $3x^2$，所以

$$
R(x)=(2x-1)^2+3x^2=7x^2-4x+1.
$$

无约束的最小点是 $2/7$，在可行区间的右边。在区间内，导数 $14x-4<0$，因此有唯一可行最小点 $x=1/4$，风险是 $7/16$。如果只把方差作为代价，会取 $x=0$，它的方差虽为零，对目标的平方损失却是 $1$。两个设置之间的比较需要同时读出均值偏离和离散。

再取 $x\in[0,1]$ 与两个噪声分量，令 $Y_x=\tau+xZ_1+(1-x)Z_2$。如果真实协方差为 $\operatorname{diag}(1,0)$，则风险为 $x^2$，取 $x=0$ 最好。若误把噪声方向写为 $\operatorname{diag}(0,1)$，计算的风险变成 $(1-x)^2$，会选 $x=1$，其真实风险却是 $1$。两块协方差的迹都为 $1$。这说明只知道总噪声强度，不能确定哪一个方向需要压低敏感度。

## 2.4　实验必须分清哪些系数

目标风险由 $m_0(x)+\operatorname{tr}A$、$B^{\mathsf T}b$ 和 $B^{\mathsf T}HB$ 共同决定。若噪声只在 $B$ 的列方向上变动，垂直于这些方向的线性响应不会出现。判断某个实验是否足够，还需要知道哪些不同响应系数会给出相同的实验均值。

**命题 2.3（已知噪声律时目标风险的可辨识条件）。** 采用定理 2.2 的已知高斯噪声模型。设未知系数向量为 $\theta\in\mathbb R^k$，允许全部实值。对每个给定 $x$，假设 $m_0(x),b(x),H(x)$ 都线性依赖于 $\theta$，并把全部实验格点的精确响应均值写为 $D\theta$，其中 $D$ 是已知实矩阵。令

$$
L_x\theta=\bigl(m_0(x)+\operatorname{tr}A,\;B^{\mathsf T}b,\;\sqrt2\,A\bigr),
\qquad u_\tau=(\tau,0,0).
$$

在右侧的直和里用实数、欧氏向量与 Frobenius 矩阵范数的平方和。则固定 $x$ 的风险对所有 $\theta$ 都能由 $D\theta$ 唯一确定，当且仅当 $\ker D\subseteq\ker L_x$。

**证明。** 由定理 2.2，$R(x;\theta)=\|L_x\theta-u_\tau\|^2$。若核包含成立，两个给出相同实验均值的系数向量之差 $\eta$ 属于 $\ker D$，所以也满足 $L_x\eta=0$。风险因而一致。

反之若存在 $\eta\in\ker D$ 且 $L_x\eta\ne0$，则任意固定 $\theta$ 与 $\theta+t\eta$（$t\in\mathbb R$）都给出同一个 $D\theta$。风险作为 $t$ 的二次多项式，最高次系数是 $\|L_x\eta\|^2>0$，故不是常数。因而由实验均值无法唯一确定风险。

这个条件可以对每个候选 $x$ 单独检查。若只需为一组噪声方向估计风险，可以容许某些响应系数未被完全估出。若更换噪声协方差，$L_x$ 可能改变，同一试验是否能分清目标风险也会随之改变。

## 习题

<div data-mb-exercise="robust-02-01">

**2.1　中心化噪声造成均值偏移。** 设 $Z\sim N(0,4)$ 且 $Y=2+Z-Z^2/2$。在目标 $\tau=0$ 下求均值、方差与风险，并分开写出线性噪声和二次噪声的方差贡献。

</div>

<div data-mb-exercise="robust-02-02">

**2.2　同样方差，不一样的交叉项。** 令 $Z$ 分别以 $1/3$、$2/3$ 的概率取 $\sqrt2$、$-1/\sqrt2$。验证它均值为零、方差为 $1$，并用命题 2.1 算 $Y=Z+Z^2$ 的方差。与同样响应在标准正态噪声下的方差比较，指出差异来自哪些矩。

</div>

<div data-mb-exercise="robust-02-03">

**2.3　改变目标会不会撞上另一边界。** 在 2.3 节的单噪声例子中，响应仍为 $Y_x=\tau+x-1+xZ+xZ^2$，可行区间仍为 $[0,1/4]$。现在风险目标改为 $\tau+h$。对任意 $h\in\mathbb R$，给出唯一最优设置，并确定使它落在左端、内部和右端的 $h$ 范围。

</div>

<div data-mb-exercise="robust-02-04">

**2.4　不只在退化协方差时会错。** 对 $Y_x=\tau+xZ_1+(1-x)Z_2$、$x\in[0,1]$，真实协方差为 $\operatorname{diag}(4,1)$，采用的协方差为 $\operatorname{diag}(1,4)$。求真实最优设置、按误设选出的设置，以及后者相对真实最优的风险增量。

</div>

<div data-mb-exercise="robust-02-05">

**2.5　在哪些方向还差一个试验点。** 在固定控制设置下，响应均值面为 $m+b_1z_1+b_2z_2+h z_1z_2$。先只在 $z=(0,0),(\pm1,0),(0,\pm1)$ 取精确的实验均值。说明哪些系数可辨识。对高斯运行噪声，分别判断 $\Sigma=\operatorname{diag}(1,0)$ 与 $\Sigma=I_2$ 时目标风险能否由这些读数唯一确定。最后说明加 $z=(1,1)$ 有什么作用。

</div>
