# 第一百二十三章 随机坐标下降的加速线性耦合与根 Lipschitz 采样

第97章建立了随机坐标下降的加权误差率，前两章进一步介绍镜像几何。坐标算法每一步只读取一项偏导，而普通凸情形的非加速方法通常只有 $O(K^{-1})$ 的误差界。本章把一个坐标梯度步与无偏坐标镜像步耦合，使两步的方差代价精确抵消，从而证明 $O(K^{-2})$ 的期望误差，并解释为何采样概率应反映坐标光滑常数的平方根。

## 123.1 坐标光滑性和两个基本步

设 $f:\mathbb R^d\to\mathbb R$ 为可微凸函数，有极小点 $x_*$。假设各坐标存在常数 $L_i>0$，使对任意 $x$、实数 $h$，

$$
f(x+he_i)\le f(x)+h\nabla_i f(x)+\tfrac12 L_i h^2 .
$$

其中 $e_i$ 是第 $i$ 个标准基向量。对给定点 $x$ 和坐标 $i$，最小化这个一维二次上界，得到坐标梯度步

$$
y^+=x-\frac{\nabla_i f(x)}{L_i}e_i,\qquad
f(y^+)\le f(x)-\frac{\nabla_i f(x)^2}{2L_i}.
$$

令 $i$ 以概率 $p_i>0$ 选取，$\sum_i p_i=1$，则条件期望进展为

$$
\mathbb E_i f(y^+)\le f(x)-\tfrac12\sum_i\frac{p_i}{L_i}\nabla_i f(x)^2.
$$

同一坐标还可以构造全梯度的无偏估计

$$
g=\frac{\nabla_i f(x)}{p_i}e_i,\qquad
\mathbb E_i g=\nabla f(x),\qquad
\mathbb E_i\|g\|_2^2=\sum_i\frac{\nabla_i f(x)^2}{p_i}.
$$

对于另一个点 $z$，作欧氏镜像步 $z^+=z-a g$（$a>0$）。对任意比较点 $u$，精确平方展开给

$$
\tfrac12\mathbb E_i\|z^+-u\|_2^2
=\tfrac12\|z-u\|_2^2-a\langle\nabla f(x),z-u\rangle
+\tfrac{a^2}2\sum_i\frac{\nabla_i f(x)^2}{p_i}.
$$

两个基本步在同一个 $x$ 处读取偏导，不需要分别查询两个坐标。

## 123.2 概率分配为何出现平方根

为使镜像步的最后一项能被梯度步的下降抵消，应比较

$$
\sum_i\frac{\nabla_i f(x)^2}{p_i}
\le C\sum_i\frac{p_i}{L_i}\nabla_i f(x)^2.
$$

要对任意梯度向量均成立，最佳的此类统一比例为 $C=\max_i L_i/p_i^2$（对只含一个非零坐标的向量可以验证必要性）。如何选择概率使 $C$ 最小？若 $\max_i L_i/p_i^2\le C$，则 $p_i\ge\sqrt{L_i/C}$，求和得 $1\ge \sum_i\sqrt{L_i}/\sqrt C$。因此最小可能的 $C$ 至少为 $S^2$，其中

$$
S=\sum_{i=1}^d\sqrt{L_i}.
$$

取

$$
\boxed{p_i=\sqrt{L_i}/S}
$$

恰有 $L_i/p_i^2=S^2$ 对所有 $i$ 成立。因此该分布是此代价比例的最优分布，且此时

$$
\sum_i\frac{\nabla_i f(x)^2}{p_i}
=S^2\sum_i\frac{p_i}{L_i}\nabla_i f(x)^2.
$$

这个概率不是简单按 $L_i$ 比例选择，而是按其平方根选择，来源在于无偏梯度估计的二阶矩中出现 $1/p_i$、同时单坐标下降率中出现 $p_i/L_i$。

## 123.3 加速耦合的权重递推

从 $y_0=z_0$ 开始，设置 $A_0=0$。第 $k$ 步选择 $a_{k+1}>0$、$A_{k+1}=A_k+a_{k+1}$ 满足

$$
A_{k+1}=S^2 a_{k+1}^2,\qquad
a_{k+1}=\frac{1+\sqrt{1+4S^2 A_k}}{2S^2}.
$$

定义耦合评价点

$$
x_{k+1}=\frac{A_k y_k+a_{k+1}z_k}{A_{k+1}}.
$$

独立于过去历史按第2节的概率选一个坐标 $i$，只查询 $g_i=\nabla_i f(x_{k+1})$，更新

$$
y_{k+1}=x_{k+1}-\frac{g_i}{L_i}e_i,\qquad
z_{k+1}=z_k-\frac{a_{k+1}g_i}{p_i}e_i .
$$

注意两步都从同一个耦合评价点读梯度，却有不同的更新基点：$y$ 步基于 $x_{k+1}$，$z$ 步基于上一镜像点 $z_k$。由于每步只观察一个分量，计算上需要能够在耦合点读取单坐标偏导；本章的迭代复杂度并不假设所有具体函数都能以常数时间形成或维护该耦合点。

## 123.4 单步势函数下降

**定理。** 上述迭代满足对任意极小点 $x_*$，

$$
\boxed{\mathbb E[f(y_K)-f(x_*)]\le
\frac{2S^2\|y_0-x_*\|_2^2}{K^2}\quad(K\ge1).}
$$

**证明。** 固定当前历史，简记 $A=A_k,A^+=A_{k+1},a=a_{k+1},x=x_{k+1},y=y_k,z=z_k$。由耦合点定义

$$
a(z-x_*)=A(x-y)+a(x-x_*).
$$

对右边与梯度配对，使用凸性 $f(x)-f(y)\le\langle\nabla f(x),x-y\rangle$ 和 $f(x)-f(x_*)\le\langle\nabla f(x),x-x_*\rangle$，得

$$
a\langle\nabla f(x),z-x_*\rangle
\ge A^+f(x)-Af(y)-a f(x_*).
$$

由第1节两个基本步的条件期望关系，

$$
\begin{aligned}
&A^+\mathbb E_i[f(y^+)-f(x_*)]
+\tfrac12\mathbb E_i\|z^+-x_*\|_2^2\\
&\le A^+[f(x)-f(x_*)]-a\langle\nabla f(x),z-x_*\rangle
+\tfrac12\|z-x_*\|_2^2\\
&\quad-\tfrac{A^+}2\sum_i\frac{p_i}{L_i}\nabla_i f(x)^2
+\tfrac{a^2}2\sum_i\frac{\nabla_i f(x)^2}{p_i}.
\end{aligned}
$$

两个最后项由概率恒等式和 $A^+=S^2a^2$ 恰好抵消。再用前面的凸性不等式，得到

$$
\mathbb E_i\!\left[A^+(f(y^+)-f(x_*))+\tfrac12\|z^+-x_*\|^2\right]
\le A(f(y)-f(x_*))+\tfrac12\|z-x_*\|^2.
$$

这就是势 $\mathcal P_k=A_k(f(y_k)-f(x_*))+\frac12\|z_k-x_*\|^2$ 的条件期望非增性。迭代全期望，利用 $A_0=0$、$z_0=y_0$、各项非负，得

$$
A_K\,\mathbb E[f(y_K)-f(x_*)]\le\tfrac12\|y_0-x_*\|^2.
$$

还需计算 $A_K$ 增长。由 $a=\sqrt{A^+}/S$ 及 $A^+-A=a$，

$$
\sqrt{A^+}-\sqrt A
=\frac{\sqrt{A^+}}{S(\sqrt{A^+}+\sqrt A)}
\ge\frac1{2S}.
$$

故从零归纳 $\sqrt{A_K}\ge K/(2S)$，即 $A_K\ge K^2/(4S^2)$，代入势界得结论。证毕。

## 123.5 强凸下的重启加速

若进一步 $f$ 关于欧氏范数 $\mu$ 强凸，$\mu>0$，则 $\|y_0-x_*\|^2\le 2(f(y_0)-f(x_*))/\mu$。因此从任意确定起点运行 $K$ 步，定理给

$$
\mathbb E[f(y_K)-f(x_*)]\le
\frac{4S^2}{\mu K^2}(f(y_0)-f(x_*)).
$$

选择 $K_0=\lceil\sqrt8 S/\sqrt\mu\rceil$，系数至多 $1/2$。现以当前 $y_{K_0}$ 为下一阶段的 $y_0=z_0$，把权重 $A_0$ 重置为零，再运行同样步数。因每阶段起点给定历史后，上一不等式仍条件成立，重复 $r$ 个阶段得

$$
\mathbb E[f(y^{(r)})-f(x_*)]\le2^{-r}(f(y^{(0)})-f(x_*)).
$$

故达到初始误差的相对比例 $\epsilon\in(0,1)$ 可取 $O((S/\sqrt\mu)\log(1/\epsilon))$ 次单坐标梯度查询（加上整数取整常数）。对同一 $L_i=L$，$S=d\sqrt L$，体现出加速的条件数依赖为 $\sqrt{L/\mu}$ 而不是 $L/\mu$。以上是期望收敛，不等价于逐路径的确定性误差界，亦不宣称给出了每个具体函数的最优常数。

## 习题

<div data-mb-exercise="ch123-ex01">

从坐标光滑性和无偏坐标估计分别推导两个基本步的条件期望公式。

</div>

<div data-mb-exercise="ch123-ex02">

证明使 $\max_i L_i/p_i^2$ 最小的分布是 $p_i=\sqrt{L_i}/S$，并核对最优比例 $S^2$。

</div>

<div data-mb-exercise="ch123-ex03">

从耦合点的凸组合关系推导梯度配对下界，再证明势函数条件期望下降，明确方差项和下降项如何抵消。

</div>

<div data-mb-exercise="ch123-ex04">

证明权重递推 $A_K\ge K^2/(4S^2)$ 并从势函数得到加速误差界。

</div>

<div data-mb-exercise="ch123-ex05">

在欧氏强凸情况下证明重启阶段的减半及总坐标查询次数；说明随机阶段起点为何可用条件期望处理。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十三章)
