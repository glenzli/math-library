# 第九十七章 随机坐标下降的加权收敛率、采样设计与误差证书

前两章的随机 Kaczmarz 迭代按行选择一个方程进行投影。若目标直接是最小化一个凸函数，也可以每次只沿一个坐标修改变量。这通常能减少每步的计算代价，不过收敛速度取决于坐标方向的曲率以及抽样概率。我们先建立精确的一步条件期望下降式，区分统一最坏情况的采样设计与某个具体矩阵的实际最优采样，再讨论强凸和秩亏最小二乘两类收敛情况。

## 97.1 坐标光滑性与条件下降

设 $F:\mathbb R^d\to\mathbb R$ 凸且 $C^1$，有最小值 $F_*=\min F$，并设每个坐标偏导在自己的方向上满足
$$
|\partial_i F(x+te_i)-\partial_i F(x)|\le L_i|t|,\qquad L_i>0.
$$
这里 $e_i$ 是标准单位向量，不要求其他坐标同时变化时仍使用同一个 $L_i$。由一维积分基本定理，
$$
F(x+te_i)\le F(x)+t\,\partial_iF(x)+\frac{L_i}2t^2 .
$$
最小化这个二次上界，取
$$
x^+=x-\frac{\partial_iF(x)}{L_i}e_i.
$$
于是对每个坐标都确定性地有 $F(x^+)\le F(x)-|\partial_iF(x)|^2/(2L_i)$。即使随机选择坐标，目标沿每条样本轨迹都不增加；这不同于一般无偏随机梯度法只在一定条件下有期望下降。

令 $i_k$ 的条件分布为固定的 $(p_1,\dots,p_d)$、$p_i>0,\sum p_i=1$，给定历史 $\mathcal F_k$ 时 $x_k$ 已确定。记 $g_k=\nabla F(x_k)$，则
$$
\mathbb E[F(x_{k+1})\mid\mathcal F_k]\le F(x_k)-\frac12\sum_{i=1}^d \frac{p_i}{L_i}(g_k)_i^2.
$$
每一步的概率是给定历史的条件分布；仅说每个 $i_k$ 的无条件边缘均为 $p$，不能保证这一步条件不等式。

## 97.2 强凸收敛率及坐标概率设计

若 $F$ 关于 Euclidean 范数为 $\mu$ 强凸（$\mu>0$），则其最小点 $x_*$ 唯一，且
$$
F(y)\ge F(x)+\langle\nabla F(x),y-x\rangle+\frac{\mu}{2}\|y-x\|_2^2 .
$$
取 $y=x_*$ 并对右端的二次函数在所有 $y$ 中求最小值得
$$
F(x)-F_*\le\frac{\|\nabla F(x)\|_2^2}{2\mu}.
$$
又以 $x_*$ 为基点利用 $\nabla F(x_*)=0$ 得 $\|x-x_*\|^2\le 2(F(x)-F_*)/\mu$。令 $c_p=\min_i p_i/L_i$，由条件下降式得到
$$
\mathbb E[F(x_{k+1})-F_*\mid\mathcal F_k]\le(1-\mu c_p)[F(x_k)-F_*].
$$
取期望并迭代，
$$
\mathbb E[F(x_k)-F_*]\le(1-\mu c_p)^k[F(x_0)-F_*],
\qquad
\mathbb E\|x_k-x_*\|^2\le\frac2\mu(1-\mu c_p)^k[F(x_0)-F_*].
$$
这里 $0<\mu c_p\le1$：强凸下界和坐标上界比较给 $\mu\le L_i$，而 $p_i\le1$。若因子为零，第一步就达到最优（期望非负差为零）。

为了最大化这一统一保证中的 $c_p$，注意 $p_i\ge c_p L_i$，求和得 $c_p\le1/\sum_iL_i$；取
$$
p_i=\frac{L_i}{\sum_j L_j}
$$
恰好达到上界，并且当所有 $L_i>0$ 时此选择唯一（若达到上界，每项不等式必须为等号）。对应每次迭代的期望误差率 $1-\mu/\sum_iL_i$。这并不是说对每一个具体函数、每一个初值都最优：分析在此前把加权梯度能量降为 $c_p\|\nabla F\|^2$，实际梯度可能只集中在几个坐标。

目标非增且非负差的期望趋零，也推出几乎处处目标差趋零：每条轨迹有非负极限，由 Fatou 极限的期望至多为零。强凸性进一步给出 $x_k\to x_*$ 几乎处处。

## 97.3 加权范数与贪心坐标

设 $D=\operatorname{diag}(L_1,\dots,L_d)$，$\|x\|_D^2=x^\top D x$。若 $F$ 在这个范数下强凸，参数为 $\mu_D>0$，即强凸二次项为 $\mu_D\|y-x\|_D^2/2$，则同样的二次最小化得到
$$
F(x)-F_*\le\frac1{2\mu_D}\nabla F(x)^\top D^{-1}\nabla F(x).
$$
均匀抽样 $p_i=1/d$ 时，条件下降正好消去这个对偶范数，给出率 $1-\mu_D/d$。这是一种替代估计：Euclidean 参数 $\mu$ 与 $\mu_D$ 不同，两条界不能只凭概率形式就断定哪一条更好。对于二次目标 $F(x)=x^\top A x/2-b^\top x$、$A$ 对称正定，最小坐标 Lipschitz 常数为 $L_i=A_{ii}$，最优加权强凸参数为 $\lambda_{\min}(D^{-1/2}AD^{-1/2})$。

若每步可访问全部梯度，可确定性选择
$$
i\in\arg\max_j \frac{(\partial_j F(x))^2}{L_j}.
$$
最大值至少是这 $d$ 个非负数的平均值；因此在上述加权强凸条件下，确定性贪心更新至少达到每步目标因子 $1-\mu_D/d$。但取得全部梯度可能比均匀抽取一个坐标昂贵，比较迭代数时要另行计算实际评价成本。

## 97.4 最小二乘、秩亏与残差证书

设 $F(x)=\tfrac12\|Ax-b\|_2^2$，列向量记 $a_i$。假设 $A$ 至少有一列非零，零列可以直接冻结；对非零列取 $L_i=\|a_i\|^2$。更新
$$
x^+=x-\frac{a_i^\top(Ax-b)}{\|a_i\|^2}e_i
$$
是该坐标上的精确线最小化。设 $y_*=P_{\operatorname{ran}A}b$，$r=Ax-y_*$，则 $e_*=b-y_*\perp\operatorname{ran}A$，所以 $F(x)-F_*=\|r\|^2/2$，$\nabla F(x)=A^\top r$，并有
$$
\|A^\top r\|^2\ge \sigma_{\min,+}(A)^2\|r\|^2 .
$$
最后一步由奇异值分解在 $\operatorname{ran}A$ 内成立，$\sigma_{\min,+}$ 是最小正奇异值。即使秩亏，仍得到目标差的梯度下界。用 $p_i=L_i/\|A\|_F^2$（只在非零列上），条件下降式给
$$
\mathbb E[F(x_{k+1})-F_*\mid\mathcal F_k]\le
\left(1-\frac{\sigma_{\min,+}(A)^2}{\|A\|_F^2}\right)(F(x_k)-F_*).
$$
所以期望目标线性收敛且 $Ax_k\to y_*$ 几乎处处（由目标差非增）。但秩亏情况下，坐标更新方向并不必然在 $(\ker A)^\perp$ 内，不能像行投影选择那样声称自动达到最小范数解或保持初始零空间分量；这里证明的是目标与预测值收敛。

可计算的后验误差由同一奇异值界推出：
$$
F(x)-F_*\le\frac{\|\nabla F(x)\|^2}{2\sigma_{\min,+}(A)^2},\qquad
\operatorname{dist}(x,\arg\min F)\le\frac{\|\nabla F(x)\|}{\sigma_{\min,+}(A)^2}.
$$
第二条令 $x_\parallel$ 为 $x$ 到解集的 Euclidean 投影，$x-x_\parallel\in(\ker A)^\perp$ 且 $\nabla F(x)=A^\top A(x-x_\parallel)$；在该空间上 $A^\top A$ 的最小正特征值为 $\sigma_{\min,+}^2$。实际把这些式子用于可靠停止须有该奇异值的正下界，不能拿一个未认证的估计值当作严格误差证书。

## 习题

<div data-mb-exercise="ch97-ex01">

从坐标 Lipschitz 条件推导二次上界及条件期望下降式，说明为何需要条件概率。

</div>
<div data-mb-exercise="ch97-ex02">

证明 Euclidean 强凸下的梯度误差界、条件线性率及最优统一概率设计；从目标非增说明几乎处处收敛。

</div>
<div data-mb-exercise="ch97-ex03">

证明 $D$ 加权强凸下均匀坐标和贪心坐标的对应率，并对正定二次目标识别 $\mu_D$。

</div>
<div data-mb-exercise="ch97-ex04">

对对角正定二次函数，求出按固定概率抽样后单坐标初始误差的精确期望衰减，并据此说明 $p_i$ 正比于 $L_i$ 未必是该具体问题的最优采样。

</div>
<div data-mb-exercise="ch97-ex05">

对秩亏或不相容最小二乘证明目标收敛率及两个后验误差证书；举例说明随机坐标更新不必保持零空间分量。

</div>

[本章习题解答](SOLUTIONS.md#第九十七章)
