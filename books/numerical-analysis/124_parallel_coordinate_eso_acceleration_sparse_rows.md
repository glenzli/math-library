# 第一百二十四章 并行随机坐标的 ESO 上界、稀疏行结构与加速

上一章通过平方根光滑常数采样加速单坐标下降。如果有多个并行处理器，可以一次选择一组坐标同时更新。但坐标间交互可能使同时做各自的一维最优步不再安全。Expected Separable Overapproximation（ESO，期望可分上逼近）用采样后的二次上界刻画这种交互；本章建立稀疏行结构下的显式 ESO 常数，并将上一章的线性耦合推广到任意具有该准则的并行抽样。

## 124.1 随机掩码与期望可分上界

设 $\mathcal S$ 是 $\{1,\ldots,d\}$ 的随机子集，$p_i=\mathbb P(i\in\mathcal S)>0$。对 $h\in\mathbb R^d$ 记掩码向量 $h_{[\mathcal S]}$，其第 $i$ 坐标为 $h_i\mathbf1_{\{i\in\mathcal S\}}$。假设凸可微函数 $f:\mathbb R^d\to\mathbb R$ 对任意 $x,h$ 满足

$$
\boxed{\mathbb E_{\mathcal S}f(x+h_{[\mathcal S]})
\le f(x)+\sum_i p_i \nabla_i f(x)h_i
+\tfrac12\sum_i p_i v_i h_i^2}
$$

其中 $v_i>0$ 为给定的 ESO 常数。注意这是对整个随机子集的条件期望上界，不要求每个具体子集都单独满足同一对角二次模型，也不要求坐标指标独立。

一种充分构造如下。若存在对称正半定矩阵 $M$，对任意 $x,h$ 有

$$
f(x+h)\le f(x)+\langle\nabla f(x),h\rangle+\tfrac12 h^\mathsf T M h,
$$

例如二次函数的 Hessian 为 $M$，或 $C^2$ 函数的 Hessian 被 $M$ 在正半定序中一致控制，则设 $P_{ij}=\mathbb P(i,j\in\mathcal S)$（对角为 $p_i$）。展开掩码二次项给

$$
\mathbb E h_{[\mathcal S]}^\mathsf T M h_{[\mathcal S]}
=\sum_{i,j}P_{ij}M_{ij}h_i h_j.
$$

记 $P\odot M$ 为逐元乘积矩阵。若 $P\odot M\preceq\operatorname{diag}(p_i v_i)$，便得到 ESO。这说明采样之间的相关性必须与目标的 Hessian 耦合一起考虑，而不是仅由每个坐标的边际概率决定。

## 124.2 固定大小均匀采样及稀疏行

设 $d\ge2$，每轮从所有大小 $\tau$ 的子集均匀选取 $\mathcal S$，其中 $1\le\tau\le d$。则单坐标与两个不同坐标的包含概率分别为

$$
p=\frac{\tau}{d},\qquad
\pi=\frac{\tau(\tau-1)}{d(d-1)} .
$$

例如第一式由包含该索引的 $\binom{d-1}{\tau-1}$ 个子集除以总数 $\binom d\tau$ 得出，第二式类似。

设 $M=B^\mathsf T B$，其中 $B$ 的每行最多有 $\omega$ 个非零坐标，$1\le\omega\le d$。记 $L_i=\sum_j B_{ji}^2$（若它为零可以单独处理无二次耦合的方向；以下假设各 $L_i>0$）。对某行，置 $b_i=B_{ji}h_i$，至多 $\omega$ 个非零。则

$$
\begin{aligned}
\mathbb E\left(\sum_{i\in\mathcal S}b_i\right)^2
&=p\sum_i b_i^2+\pi\sum_{i\ne k}b_ib_k\\
&=(p-\pi)\sum_i b_i^2+\pi(\sum_i b_i)^2\\
&\le[p+\pi(\omega-1)]\sum_i b_i^2.
\end{aligned}
$$

最后一步用 Cauchy–Schwarz $(\sum b)^2\le\omega\sum b^2$。对所有行求和，得

$$
\mathbb E h_{[\mathcal S]}^\mathsf T M h_{[\mathcal S]}
\le p\beta_\tau\sum_i L_i h_i^2,\qquad
\beta_\tau=1+\frac{(\omega-1)(\tau-1)}{d-1}.
$$

故可取 ESO 常数 $v_i=\beta_\tau L_i$。单坐标 $\tau=1$ 时 $\beta_\tau=1$ 无交互损失；若全部坐标同时更新，$\beta_d=\omega$。若每行仅一个非零，$\omega=1$，所有并行规模都可用 $\beta_\tau=1$，反映了二次上界完全按坐标分离。若 $d=1$，直接取 $\tau=1,\beta_\tau=1$，不使用含 $d-1$ 的公式。

## 124.3 并行梯度步与匹配的镜像度量

现在回到任意满足 ESO 的随机方式和一般正概率 $p_i$。在给定评价点 $x$，取 $h_i=-\nabla_i f(x)/v_i$，并行梯度步

$$
y^+=x-\sum_{i\in\mathcal S}\frac{\nabla_i f(x)}{v_i}e_i
$$

满足

$$
\mathbb E_{\mathcal S} f(y^+)\le f(x)-\tfrac12\sum_i\frac{p_i}{v_i}\nabla_i f(x)^2.
$$

构造无偏掩码梯度 $\widehat g_i=\mathbf1_{\{i\in\mathcal S\}}\nabla_i f(x)/p_i$，则 $\mathbb E\widehat g=\nabla f(x)$。选择对角正定度量

$$
D=\operatorname{diag}(v_i/p_i^2),\qquad \|z\|_D^2=z^\mathsf TDz .
$$

无偏估计的对偶平方范数有精确恒等式

$$
\mathbb E\|\widehat g\|_{D^{-1}}^2
=\sum_i\frac{\nabla_i f(x)^2}{p_i}\frac{p_i^2}{v_i}
=\sum_i\frac{p_i}{v_i}\nabla_i f(x)^2.
$$

这里没有交叉项因为 $D^{-1}$ 对角，因此不需要各坐标独立。作镜像步 $z^+=z-aD^{-1}\widehat g$，即只在选中坐标上将 $z_i$ 减去 $a p_i\nabla_i f(x)/v_i$。平方展开给

$$
\tfrac12\mathbb E\|z^+-u\|_D^2
=\tfrac12\|z-u\|_D^2-a\langle\nabla f(x),z-u\rangle
+\tfrac{a^2}2\sum_i\frac{p_i}{v_i}\nabla_i f(x)^2.
$$

梯度步下降量与镜像步方差项具有完全相同的坐标权，这正是选择 $D_i=v_i/p_i^2$ 的原因。

## 124.4 加速并行算法和误差率

设 $f$ 有极小点 $x_*$，从 $y_0=z_0$、$A_0=0$ 开始。每步设置

$$
a_{k+1}=\frac{1+\sqrt{1+4A_k}}2,\quad
A_{k+1}=A_k+a_{k+1}=a_{k+1}^2,\quad
x_{k+1}=\frac{A_k y_k+a_{k+1}z_k}{A_{k+1}}.
$$

在 $x_{k+1}$ 处查询随机子集 $\mathcal S_k$ 对应的偏导，并使用第3节的梯度步与镜像步。假设每轮在给定过去后服从同一个满足 ESO 的采样律（无需跨轮完全独立，只要求所用条件分布一致）。

**定理。** 迭代满足

$$
\boxed{
\mathbb E[f(y_K)-f(x_*)]
\le \frac{2}{K^2}\sum_i\frac{v_i}{p_i^2}|(y_0-x_*)_i|^2.
}
$$

**证明。** 与上一章同样，耦合点关系和凸性给 $a\langle\nabla f(x),z-x_*\rangle\ge A^+f(x)-Af(y)-a f(x_*)$。乘梯度步下降界以 $A^+$，加镜像步期望平方展开，两个含 $\sum_i p_i\nabla_i f(x)^2/v_i$ 的项由于 $A^+=a^2$ 恰抵消，得

$$
\mathbb E\left[A^+(f(y^+)-f(x_*))+\tfrac12\|z^+-x_*\|_D^2
\mid\text{过去}\right]
\le A(f(y)-f(x_*))+\tfrac12\|z-x_*\|_D^2.
$$

从而势函数全期望非增。$A_0=0$、$z_0=y_0$，且 $\sqrt{A_{k+1}}-\sqrt{A_k}\ge1/2$（同上一章计算，此处比例常数已吸收到 $D$），所以 $A_K\ge K^2/4$。于是 $A_K\mathbb E[f(y_K)-f(x_*)]\le\|y_0-x_*\|_D^2/2$，即所述界。证毕。

## 124.5 并行尺度与坐标结构

当单坐标选择 $\tau=1$、$v_i=L_i$、$p_i=\sqrt{L_i}/S$，有 $D=S^2I$。本章定理恢复上一章的 $2S^2\|y_0-x_*\|^2/K^2$；算法的权重与镜像步也可通过将本章 $A_k,a_k$ 同时除以 $S^2$ 与上一章等价。这核对了度量选择并没有改变单坐标特例的真实常数。

对第2节固定 $\tau$ 均匀采样，$v_i=\beta_\tau L_i,p_i=\tau/d$，因此

$$
\mathbb E[f(y_K)-f(x_*)]
\le\frac{2\beta_\tau d^2}{\tau^2K^2}
\sum_i L_i|(y_0-x_*)_i|^2 .
$$

故在固定初始加权距离及目标误差 $\epsilon>0$ 时，充分的轮数为

$$
K\ge\frac d\tau\sqrt{\frac{2\beta_\tau\sum_iL_i|(y_0-x_*)_i|^2}{\epsilon}}.
$$

与均匀单坐标的同一证明上界相比，轮数尺度改善为 $\tau/\sqrt{\beta_\tau}$。若可用 $\tau$ 个并行处理器、所选偏导可并行获得且耦合点维护和通信开销较小，才可能把这种轮数改善转化为运行时间收益；串行查询总数为 $\tau K$，上述公式并未自动给相同程度的总算术工作量下降。稀疏行上界中 $\omega$ 决定并行坐标相互影响程度：$\omega\ll d$ 时可允许较大并行度而交互损失仍有限。

对二次上界行完全分离（$\omega=1$），所有 $\tau$ 同时可用 $\beta_\tau=1$，在此公式中得到理想的轮数线性改善。对稠密行 $\omega=d$，则 $\beta_\tau=\tau$，轮数改善变成 $\sqrt\tau$，说明必须将并行抽样的交互作用计入理论模型。

## 习题

<div data-mb-exercise="ch124-ex01">

从全局矩阵二次上界推导掩码采样的期望二次型，并说明 $P\odot M\preceq\operatorname{diag}(p_i v_i)$ 如何给 ESO。

</div>

<div data-mb-exercise="ch124-ex02">

对固定大小 $\tau$ 的均匀采样计算单、双包含概率，利用稀疏行上的 Cauchy–Schwarz 证明 $v_i=\beta_\tau L_i$ 的显式 ESO。

</div>

<div data-mb-exercise="ch124-ex03">

从 ESO 得到并行梯度步的下降，推导无偏掩码梯度在度量 $D^{-1}$ 下的二阶矩及镜像步骤的精确平方展开。

</div>

<div data-mb-exercise="ch124-ex04">

证明同基点线性耦合的加速势函数并推导 $2\|y_0-x_*\|_D^2/K^2$ 期望误差率。

</div>

<div data-mb-exercise="ch124-ex05">

对固定大小均匀采样核对轮数改善尺度，分别讨论 $\omega=1$ 和 $\omega=d$，说明为何不能无条件把并行轮数改善视为等比例的总工作量节省。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十四章)
