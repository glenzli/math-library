# 第一百二十五章 复合凸优化的随机块近端坐标下降

上一章讨论光滑目标的并行随机坐标与 ESO。许多实际问题还含有分块可分的非光滑惩罚，例如稀疏绝对值、组范数或盒约束。本章在串行随机块选择下构造近端更新，证明无需对整个非光滑项作全局近端映射也能得到期望收敛率及可检验的复合驻点证书。若惩罚按坐标块分离，每轮只需求一个低维近端子问题。未选块保持不变，仍可用全局复合目标的下降衡量这种局部操作的收益。

## 125.1 分块模型和问题假设

设有限维欧氏空间为正交块直和 $X=X_1\oplus\cdots\oplus X_B$，写 $x=(x_1,\ldots,x_B)$，$U_i h_i$ 将块向量嵌入原空间。考虑

$$
F(x)=f(x)+g(x),\qquad g(x)=\sum_{i=1}^B g_i(x_i).
$$

假设 $f$ 为全空间上可微凸函数，各 $g_i$ 为 proper（非恒无穷且从不取负无穷）、闭凸函数。假设 $F$ 存在有限最小值 $F_*$ 及一个最优点 $x_*$，初值 $x^0\in\operatorname{dom}g$。

给每块一个 $L_i>0$，并假设沿块的光滑上界

$$
f(x+U_i h)\le f(x)+\langle\nabla_i f(x),h\rangle+\frac{L_i}{2}\|h\|^2 .
$$

例如沿块的梯度具有相应 Lipschitz 常数时，通过线积分即得此上界。不同块的 $L_i$ 可差别很大，不要求全梯度统一的最大 Lipschitz 常数作为每步尺度。

## 125.2 近端块更新与逐步下降

在给定 $x$ 的情况下，定义每块的模型增量

$$
\phi_i(h;x)=\langle\nabla_i f(x),h\rangle+\frac{L_i}{2}\|h\|^2
+g_i(x_i+h)-g_i(x_i).
$$

它关于 $h$ 为 $L_i$ 强凸、下半连续的 proper 函数，因凸项有仿射下界且二次项正定，存在唯一最小点。记

$$
h_i(x)=\operatorname{prox}_{g_i/L_i}(x_i-L_i^{-1}\nabla_i f(x))-x_i .
$$

配方证明它恰为模型的最小点。由模型强凸性及最优性，与 $h=0$ 比较，得

$$
\phi_i(h_i(x);x)\le-\frac{L_i}{2}\|h_i(x)\|^2,
$$

因为 $\phi_i(0;x)=0$。当只更新这一块时，原目标由块上界及其他 $g$ 项不变而满足

$$
F(x+U_i h_i(x))\le F(x)+\phi_i(h_i(x);x)
\le F(x)-\frac{L_i}{2}\|h_i(x)\|^2.
$$

更新保持可行性，而且目标沿任一抽样路径都单调非增。用 $p_i>0$、$\sum_i p_i=1$ 表示固定采样概率，每次在当前迭代及过去历史给定后按该分布选一个块，得到 $x^{k+1}=x^k+U_{I_k}h_{I_k}(x^k)$。设 $p_{\min}=\min_i p_i$。条件期望给

$$
\mathbb E[F(x^{k+1})\mid x^k]\le F(x^k)-\frac12\sum_i p_i L_i\|h_i(x^k)\|^2.
$$

记复合块残差平方为 $\mathcal R(x)^2=\sum_i p_i L_i\|h_i(x)\|^2$。这不是单纯的光滑梯度范数：例如约束边界处梯度本身不为零也可能最优。

## 125.3 凸函数的一步距离比较

定义加权范数

$$
\|z\|_M^2=\sum_i\frac{L_i}{p_i}\|z_i\|^2.
$$

对 $0\le\theta\le p_{\min}$，以试探步 $d_i=\theta(x_{*,i}-x_i)/p_i$ 比较最小模型增量。因为 $\theta/p_i\in[0,1]$，由 $g_i$ 凸性，

$$
g_i(x_i+d_i)-g_i(x_i)\le\frac{\theta}{p_i}(g_i(x_{*,i})-g_i(x_i)).
$$

再利用模型最优性，取条件期望，

$$
\begin{aligned}
\mathbb E[F(x^+)\mid x]
&\le F(x)+\sum_i p_i\phi_i(d_i;x)\\
&\le F(x)+\theta\langle\nabla f(x),x_*-x\rangle+
\theta(g(x_*)-g(x))+\tfrac12\theta^2\|x-x_*\|_M^2\\
&\le (1-\theta)F(x)+\theta F_*+\tfrac12\theta^2\|x-x_*\|_M^2 .
\end{aligned}
$$

最后用 $f$ 凸的一阶切平面下界。令 $\Delta(x)=F(x)-F_*\ge0$，于是

$$
\boxed{\mathbb E[\Delta(x^+)\mid x]\le(1-\theta)\Delta(x)+\tfrac12\theta^2\|x-x_*\|_M^2,\quad0\le\theta\le p_{\min}.}
$$

这里 $\theta$ 只是证明中用于与最优点作插值的比较参数，实际算法仍执行整个选中块的近端步，不需要知道 $x_*$ 或计算 $\theta$。

## 125.4 有界初始子水平集上的期望次线性率

若对初始子水平集 $\{F(x)\le F(x^0)\}$ 有 $\|x-x_*\|_M\le R$，则逐步下降保证所有实际迭代都满足这个距离界。定义 $\Delta_k=\mathbb E\Delta(x^k)$，由上节有

$$
\Delta_{k+1}\le(1-\theta)\Delta_k+\tfrac12\theta^2R^2 .
$$

取 $k_0\ge2/p_{\min}$，在证明中选择 $\theta_k=2/(k+k_0)$，并令 $C=\max(k_0\Delta_0,2R^2)$。归纳得

$$
\boxed{\Delta_k\le\frac{C}{k+k_0}.}
$$

验证：$k=0$ 成立。设 $t=k+k_0$，代入归纳假设，

$$
\Delta_{k+1}\le\frac Ct-\frac{2C-2R^2}{t^2}
\le\frac Ct-\frac C{t^2}\le\frac C{t+1}.
$$

此结果明确依赖初始子水平集的加权半径，并不在没有距离控制的任意凸目标上直接使用。采样概率通过 $p_{\min}$ 和加权半径影响常数；若某块长期几乎不被选中，则这两个因素都可能成为代价。

## 125.5 加权强凸情形的线性率

进一步假设 $F$ 在其定义域关于 $\|\cdot\|_M$ 为 $\mu$ 强凸，$\mu>0$。最优性和强凸性给

$$
\Delta(x)\ge\frac{\mu}{2}\|x-x_*\|_M^2.
$$

这一结论也可不借次梯度直接证明：在 $x_*$ 与 $x$ 的连线使用强凸不等式及 $x_*$ 的最小值性质，然后令向 $x$ 的比例趋零。于是第3节变为

$$
\mathbb E[\Delta(x^+)\mid x]\le
(1-\theta+\theta^2/\mu)\Delta(x).
$$

取 $\theta=\min(p_{\min},\mu/2)>0$，有 $\theta^2/\mu\le\theta/2$，故

$$
\boxed{\mathbb E\Delta(x^k)\le(1-\theta/2)^k\Delta(x^0).}
$$

同样该 $\theta$ 仅用于分析。若只已知普通欧氏强凸常数 $\mu_0$，由于 $\|z\|_M^2\le(\max_i L_i/p_i)\|z\|^2$，可取 $\mu=\mu_0/(\max_i L_i/p_i)$。这个转换给保守的可说明常数，不将它宣称为所有概率下的最优速度。

## 125.6 残差验收、几乎处处行为与一个稀疏例子

对第2节的残差下降取全期望并逐步求和，

$$
\sum_{k=0}^{K-1}\mathbb E\mathcal R(x^k)^2
\le2(F(x^0)-F_*).
$$

于是至少一项期望平方残差不超过 $2\Delta_0/K$；若均匀随机抽一个过去的迭代点，其期望平方残差也受这个界控制。令 $K\to\infty$，由 Tonelli 得 $\sum_k\mathcal R(x^k)^2<\infty$ 几乎处处，因此每块残差都趋零。近端映射连续、$f$ 可微凸的梯度在全空间连续，故 $h_i(x)$ 连续。如果迭代子水平集有界，任意聚点的所有残差都为零；近端最优性给 $0\in\nabla_i f(x)+\partial g_i(x_i)$ 对每块成立，同分块直和及凸性推出 $x$ 为全局最优点。在强凸情形，最优点唯一且子水平集有界，所以迭代几乎处处收敛于它；这不需假设每步都会更新所有块。

例如 $f(x)=\|Bx-y\|^2/2$、$g(x)=\lambda\sum_i|x_i|$（$\lambda\ge0$），每块一个标量，若第 $i$ 列 $B_i$ 非零，$L_i=\|B_i\|^2$。块近端点就是软阈值

$$
x_i^+=\operatorname{sgn}(z)\max(|z|-\lambda/L_i,0),
\qquad z=x_i-B_i^\mathsf T(Bx-y)/L_i.
$$

它可以在一次更新中把坐标精确置零，而普通梯度步不能直接处理绝对值零点的次梯度。这展示复合坐标法的实用价值；若某列为零，仍可任取正的模型 $L_i$ 而保持理论条件。

## 习题

<div data-mb-exercise="ch125-ex01">

从块模型推导近端更新公式、强凸下降不等式及条件期望残差下降。

</div>

<div data-mb-exercise="ch125-ex02">

利用试探步 $\theta(x_{*,i}-x_i)/p_i$ 推导加权范数的一步最优距离比较，解释 $\theta\le p_{\min}$ 的必要作用。

</div>

<div data-mb-exercise="ch125-ex03">

证明有界子水平集上的 $O(1/k)$ 期望函数误差，核对归纳常数和实际算法为何无需知道最优点。

</div>

<div data-mb-exercise="ch125-ex04">

由加权强凸性推导期望线性率，并证明有界子水平集情形残差几乎处处趋零、聚点最优。

</div>

<div data-mb-exercise="ch125-ex05">

对带 $\ell^1$ 惩罚的最小二乘推导软阈值坐标步，并说明坐标为零时的最优性验收条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十五章)
