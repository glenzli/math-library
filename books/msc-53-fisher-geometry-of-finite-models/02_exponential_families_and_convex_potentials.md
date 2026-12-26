# 对数配分函数如何生成 Hessian 度量

在三个结果上，可以另选两个实数来控制它们的相对概率，再把得到的权重归一化。这个归一化看似只是把三个数除以总和。取对数并求导之后，总和却能直接给出可观测量的均值和协方差。这样，第一章从概率定义的内积，就可以由一个标量函数的二阶导数统一计算。沿某一参数方向单独求二阶导，所得就是相应可观测量的方差。若这个量在三个结果上都取同一个值，这个方向便不能改变任何一个结果的概率。

## 从权重归一化到协方差

设 $m\ge2$、$d\ge1$，选固定的权重 $w_i>0$ 与向量 $T_i\in\mathbb R^d$（$1\le i\le m$）。对自然参数 $\theta\in\mathbb R^d$，定义对数配分函数与概率

$$
 \psi(\theta)=\log\sum_{i=1}^m w_i e^{\theta\cdot T_i},\qquad
 p_i(\theta)=w_i e^{\theta\cdot T_i-\psi(\theta)}.
$$

每项为正，且概率和为一，因此 $p(\theta)$ 落在第一章的单纯形内。这样得到的是一个有限指数族。令 $\operatorname E_\theta T=\sum_i p_i(\theta)T_i$，并对任意 $a,b\in\mathbb R^d$ 定义
$\operatorname{Cov}_\theta(a\cdot T,b\cdot T)=\operatorname E_\theta[(a\cdot(T-\operatorname E_\theta T))(b\cdot(T-\operatorname E_\theta T))]$，其中有限期望按上面的权重计算。

**定理 2.1（Fisher 矩阵是 Hessian）。** 对上述有限指数族，

$$
 \nabla\psi(\theta)=\operatorname E_\theta T,\qquad
 a^{\mathsf T}\nabla^2\psi(\theta)b
 =\operatorname{Cov}_\theta(a\cdot T,b\cdot T).
$$

因此第一章的诱导 Fisher 矩阵为 $\nabla^2\psi(\theta)$。它处处正定，当且仅当 $\{T_i-T_1:1\le i\le m\}$ 张成 $\mathbb R^d$。

**证明。** 对有限和求导，再除以该和，得到
$\partial_a\psi=\sum_i p_i(\theta)(a\cdot T_i)$。因此第 $i$ 项的对数概率沿 $a$ 方向的导数为

$$
 \partial_a\log p_i=a\cdot(T_i-\operatorname E_\theta T).
$$

把这些得分的乘积按概率求和，正是所给协方差。另一方面，对 $b$ 方向求 $\partial_a\psi$ 的导数，并代入
$\partial_b p_i=p_i\,b\cdot(T_i-\operatorname E_\theta T)$，得到

$$
 \partial_b\partial_a\psi
  =\sum_i p_i(a\cdot T_i)\bigl(b\cdot(T_i-\operatorname E_\theta T)\bigr).
$$

将 $a\cdot T_i$ 替换成 $a\cdot(T_i-\operatorname E_\theta T)$ 不改变这个和，因为第二个因子的均值为零。于是 Hessian 与协方差相同。

对 $a=b$，协方差是方差。由于每个 $p_i>0$，方差为零当且仅当所有 $a\cdot T_i$ 一样，即 $a$ 与所有 $T_i-T_1$ 正交。若这些差张成整个空间，等号迫使 $a=0$，矩阵正定。若无法张成，取一个非零的正交向量，得到一个零方差方向。$\square$

例如对两个结果取 $T_0=0,T_1=1$ 和相等权重，则 $\psi(\theta)=\log(1+e^\theta)$，成功概率为 $p=e^\theta/(1+e^\theta)$。矩阵化为数值 $\psi''=p(1-p)$。这里参数 $\theta$ 是对数优势比，第一章用的坐标则是概率 $p$ 本身。二者的度量系数不同，但代入 $dp=p(1-p)\,d\theta$ 就能核对两种表达一致。

## 均值也能用作坐标

**命题 2.2（自然参数与均值参数）。** 在定理 2.1 的张成条件下，映射 $\eta=\nabla\psi(\theta)$ 是从 $\mathbb R^d$ 到其开像的微分同胚。用逆映射 $\theta(\eta)$ 定义
$\psi^\star(\eta)=\theta(\eta)\cdot\eta-\psi(\theta(\eta))$，则 $\nabla_\eta\psi^\star=\theta$，且

$$
 \nabla_\eta^2\psi^\star(\eta)
     =\bigl(\nabla_\theta^2\psi(\theta(\eta))\bigr)^{-1}.
$$

右式也是 Fisher 度量在 $\eta$ 坐标中的矩阵。

**证明。** Hessian 正定，故逆函数定理说明 $\eta$ 是局部坐标，并且 $\eta(\mathbb R^d)$ 开。对 $\theta\ne\phi$，令 $u=\phi-\theta$，沿线段积分得到

$$
 \bigl(\nabla\psi(\phi)-\nabla\psi(\theta)\bigr)\cdot u
  =\int_0^1 u^{\mathsf T}\nabla^2\psi(\theta+tu)u\,dt>0.
$$

所以 $\eta$ 全局单射，局部光滑逆在开像上互相吻合，给出光滑全局逆。对 $\psi^\star$ 求微分时，
$d(\theta\cdot\eta)=\theta\cdot d\eta+\eta\cdot d\theta$，后一项与 $d\psi=\eta\cdot d\theta$ 抵消，因而梯度为 $\theta$。从 $D_\theta\eta=\nabla_\theta^2\psi$ 得
$D_\eta\theta=(\nabla_\theta^2\psi)^{-1}$，这就给出第二式。最后记 $H=\nabla_\theta^2\psi$，在均值坐标中改变一个向量 $u$ 会在自然坐标中改变 $H^{-1}u$，因而所得内积矩阵为 $(H^{-1})^{\mathsf T}H H^{-1}=H^{-1}$。$\square$

## 相对熵为什么有方向

对完全支持在同一有限集合上的分布 $p,q$，定义相对熵
$D(p\Vert q)=\sum_i p_i\log(p_i/q_i)$。注意求期望的权重来自第一个分布。在同一个指数族中，直接相减得

$$
 \log\frac{p_i(\theta)}{p_i(\phi)}
   =(\theta-\phi)\cdot T_i-\psi(\theta)+\psi(\phi).
$$

因此有限求和立即给出下式。

**命题 2.3（相对熵与切平面的差）。** 对同一个有限指数族的自然参数 $\theta,\phi$，

$$
 D\bigl(p(\theta)\Vert p(\phi)\bigr)
 =\psi(\phi)-\psi(\theta)-\nabla\psi(\theta)\cdot(\phi-\theta).
$$

在满秩情形，若 $\theta\ne\phi$，该值严格正。若 $\phi=\theta+h$ 且 $h\to0$，则

$$
 D\bigl(p(\theta)\Vert p(\theta+h)\bigr)
  =\tfrac12 h^{\mathsf T}\nabla^2\psi(\theta)h+o(\|h\|^2).
$$

**证明。** 在前面的对数比公式中按 $p_i(\theta)$ 求和，使用 $\operatorname E_\theta T=\nabla\psi(\theta)$ 即得第一式。令 $h=\phi-\theta$，这一式的右侧由一维 Taylor 积分余项写成

$$
 \int_0^1 (1-t)\,h^{\mathsf T}\nabla^2\psi(\theta+th)h\,dt .
$$

如果 $h\ne0$ 且 Hessian 处处正定，积分正。连续性也说明把 Hessian 换成 $\nabla^2\psi(\theta)$ 的误差为 $o(\|h\|^2)$，积分权重为 $\int_0^1(1-t)\,dt=1/2$。$\square$

几何上，第一式是 $\psi(\phi)$ 与在 $\theta$ 处的切平面外插到 $\phi$ 时的高度差。这就解释了交换参数时，计算所用的切平面会改变。局部二阶项却由同一个 Fisher 内积给出。

**延伸阅读。** Nielsen 的综述例 2、式 (95) 将指数族的 Fisher 信息与对数归一化函数的 Hessian 关联，后续章节进一步讨论对偶几何。本章在有限族里直接证明 Hessian、均值坐标和相对熵公式。[Nielsen，*An Elementary Introduction to Information Geometry*，2020，例 2](https://franknielsen.github.io/entropy-22-01100-v2.pdf#page=23)

## 练习

<div data-mb-exercise="fgm02-logistic-hessian">

**2.1。** 对二结果指数族取 $T_0=0,T_1=1$、权重都为 $1$。求成功概率 $p$、$\nabla\psi$ 和 $\nabla^2\psi$，并由自然参数到 $p$ 的变换恢复第一章的 Bernoulli 度量。

</div>

<div data-mb-exercise="fgm02-redundant-statistics">

**2.2。** 在二维自然参数中取 $T_1=(0,0),T_2=(1,1),T_3=(2,2)$，权重都为 $1$。明确写出一个零度量方向，证明沿该方向移动参数不改变分布，并求 Hessian 的秩。

</div>

<div data-mb-exercise="fgm02-three-level-variance">

**2.3。** 对三个结果取 $T_1=0,T_2=1,T_3=2$、权重都为 $1$。在 $\theta=0$ 计算 $\psi(0)$、$\psi'(0)$、$\psi''(0)$ 和微小正向参数变化的相对熵二阶系数。

</div>

<div data-mb-exercise="fgm02-asymmetric-kl">

**2.4。** 取 Bernoulli 的成功概率分别为 $p=1/4$ 和 $q=1/2$。用有限求和算出 $D(p\Vert q)$ 与 $D(q\Vert p)$，比较二者。此处以成功概率标识整个 Bernoulli 分布。

</div>

<div data-mb-exercise="fgm02-categorical-dual">

**2.5。** 令 $T_1=(1,0),T_2=(0,1),T_3=(0,0)$ 且权重都为 $1$。对分布 $(a,b,c)$，求自然参数 $\theta$ 和均值参数 $\eta$。算自然参数中的 Fisher 矩阵及其逆，核对逆矩阵与解答 1.1 一致。

</div>
