# 第二十四章　随机标签分块的数目、大小频率与 Poisson 极限

上一章得到同一种随机分块的两种构造：向过去的合并终止过程和向前的逐个加入标签过程。它们不仅能算每份小样本分块概率，还能阐明大样本规律。总块数虽然随样本增加而增长，却只按对数阶增长；与此同时，固定大小的块具有有限的随机数目。本章从有限分块的概率出发计算这些统计量，严格区分总数的集中、有限大小频率的联合极限及每个实际分块必须满足的样本量约束。

## 24.1 总块数的独立增量

固定 $\theta>0$。令 $K_n$ 为第 $n$ 个标签加入后的总块数。对 $i=1,\ldots,n$，记 $B_i$ 为第 $i$ 个标签对应的新增块指示变量，取值一表示该样本独自开启新块、零表示进入已有块。上一章的递增规则给定任意历史，新增块的条件概率恒为

$$
p_i=\frac{\theta}{\theta+i-1}.
$$

特别地 $p_1=1$。这个概率不依赖各旧块的大小，所以新增事件具有比整个分块过程更简单的独立结构。

**定理 24.1（总块数的分布、矩与尺度）。** 随机变量 $B_i$ 相互独立，各自服从参数 $p_i$ 的 Bernoulli 分布；并且

$$
K_n=\sum_{i=1}^n B_i,\qquad
\mathbb E z^{K_n}
=\prod_{i=1}^n\frac{\theta z+i-1}{\theta+i-1}.
$$

设 $\mu_n=\mathbb E K_n$、$\sigma_n^2=\operatorname{Var}(K_n)$，则

$$
\begin{aligned}
\mu_n&=\sum_{i=1}^n p_i=\theta\log n+O(1),\\
\sigma_n^2&=\sum_{i=1}^n p_i(1-p_i)
=\theta\log n+O(1).
\end{aligned}
$$

因此 $K_n/(\theta\log n)\to1$ 依概率成立。

**证明。** 对任意给定的有限增量序列，在指定前 $i-1$ 个增量的事件上，完整分块历史给出的新增条件概率为 $p_i$；将条件历史积分掉之后，仍为这个值（零概率的历史无须条件化）。对各增量取值依次使用条件概率或条件期望，得到联合质量函数等于各 Bernoulli 质量函数的乘积，所以独立。块数逐次新增恰由指示变量记录，故总块数为其和；独立性给生成函数为 $\prod_i(1-p_i+p_i z)$，化简即为上式。

由独立性得到均值、方差的有限和。对 $i\ge1$，差 $\left|1/(\theta+i-1)-1/i\right|=|1-\theta|/[i(\theta+i-1)]$ 可积求和：后一分母大于等于 $\min(1,\theta)i^2$，故差的级数绝对收敛。结合调和和 $h_n=\log n+O(1)$，得到均值渐近式。同时 $p_i^2\le \theta^2/[\min(1,\theta)^2i^2]$，所以 $\sum_i p_i^2$ 有界，给方差同样主阶。最后将均值、方差分别除以 $\theta\log n$ 及其平方，利用 Chebyshev 不等式得到依概率收敛。$\square$

生成函数还给出起始数目的小样本精确分布。例如 $n=3$ 时，

$$
\mathbb E z^{K_3}
=\frac{z(\theta z+1)(\theta z+2)}
{(\theta+1)(\theta+2)},
$$

与上一章按标签分块得到的三种块数概率完全一致。

**定理 24.2（总块数的中心极限定理）。** 对固定 $\theta>0$，

$$
\frac{K_n-\mu_n}{\sigma_n}\ \Rightarrow\ N(0,1).
$$

其中 $\Rightarrow$ 表示分布收敛。

**证明。** 写 $D_i=B_i-p_i$，则 $\mathbb E D_i=0$、$|D_i|\le1$，并有 $\mathbb E|D_i|^3\le\mathbb E D_i^2=p_i(1-p_i)$。固定实数 $t$，用指数函数的 Taylor 余项，

$$
\mathbb E e^{itD_i/\sigma_n}
=1-\frac{t^2}{2\sigma_n^2}\mathbb E D_i^2+R_{n,i},
\qquad
|R_{n,i}|\le\frac{|t|^3}{6\sigma_n^3}\mathbb E|D_i|^3.
$$

由于 $\sigma_n^2\to\infty$，所有因子与一的差一致趋零，且 $\sum_i|R_{n,i}|\le |t|^3/(6\sigma_n)\to0$。记因子的增量为 $u_{n,i}$，由上述余项估计，$\sum_i |u_{n,i}|$ 有界而 $\max_i|u_{n,i}|=O(\sigma_n^{-2})$，故 $\sum_i|u_{n,i}|^2\to0$。对充分大的 $n$，在一的邻域使用对数展开 $\log(1+u)=u+O(|u|^2)$，于是独立性给归一化和的特征函数满足

$$
\begin{aligned}
\sum_{i=1}^n\log(1+u_{n,i})
&=\sum_{i=1}^n\left[-\frac{t^2}{2\sigma_n^2}\mathbb E D_i^2+R_{n,i}\right]+o(1)\\
&\longrightarrow-\frac{t^2}{2}.
\end{aligned}
$$

指数化得到点态极限 $e^{-t^2/2}$，即标准正态的特征函数。本处引用概率论的 Lévy 特征函数连续性定理：若概率分布特征函数逐点收敛为在零连续的特征函数，则相应分布弱收敛。极限函数满足这个条件，故得结论。$\square$

## 24.2 固定块的出现概率与阶乘矩

记下降阶乘 $x^{\underline a}=x(x-1)\cdots(x-a+1)$（$a$ 是非负整数，零阶约定为一）。继续令 $C_j$ 表示大小 $j$ 的块数，考虑非负整数 $a_1,\ldots,a_J$，其中 $J\ge1$ 固定；设

$$
m=\sum_{j=1}^J j a_j,\qquad r=\sum_{j=1}^J a_j.
$$

$m$ 是所指定的全部块占用的标签数，$r$ 是指定块数，两者一般不同。

**定理 24.3（有限样本的混合阶乘矩）。** 若 $m\le n$，则

$$
\mathbb E\prod_{j=1}^J C_j^{\underline{a_j}}
=\frac{n^{\underline m}}{(\theta+n-m)^{\overline m}}
 \prod_{j=1}^J\left(\frac{\theta}{j}\right)^{a_j}.
$$

若 $m>n$，左端为零。特别地，对 $1\le j\le n$，

$$
\mathbb E C_j=\frac{\theta}{j}
\frac{n^{\underline j}}{(\theta+n-j)^{\overline j}}.
$$

**证明。** 先选定一族互不相交的标签子集，将它们分别指定为最后分块中的一个块。大小为 $j$ 的选定块有 $a_j$ 个，同一大小内有序排列；不同大小之间有预先固定的槽位次序。选择方式总数为

$$
\frac{n^{\underline m}}{\prod_{j=1}^J (j!)^{a_j}}.
$$

因为可按槽位顺次填入 $m$ 个不同标签，再消去各块内部的排列。这里未再除以 $a_j!$，正因为下降阶乘记录的是有序选择不同块的数目。

对任一份已指定的互不相交标签块，设其补集大小为 $n-m$。全分块若含这些块，其余块必形成补集上的一份普通分块 $\rho$。由上一章定理23.1，该全分块权重可写为

$$
\frac{\theta^r(\theta)^{\overline{n-m}}}{(\theta)^{\overline n}}
\prod_{j=1}^J ((j-1)!)^{a_j}\,p_{n-m}(\rho).
$$

当补集为空时定义空分块概率为一。对全部补集分块求和，最后的概率因子之和为一；因此这个系数就是所指定块全部出现的概率。将它乘上选择数，按 $j!/(j-1)!=j$ 及两上升阶乘之比化简，得到所求混合阶乘矩。若 $m>n$，没有可能同时选择足够的互异标签，因此阶乘乘积恒为零。$\square$

取 $\theta=1$ 时，分子 $n^{\underline m}$ 与分母 $(1+n-m)^{\overline m}$ 正好是同一组整数因子的逆序，所以对全部 $m\le n$ 的组合，混合阶乘矩恰为 $\prod_j j^{-a_j}$。这在有限样本中已很像独立 Poisson 变量的阶乘矩；但如果 $m>n$，阶乘矩会被样本量上限切断，故有限样本不是一族真正独立的 Poisson 变量。

## 24.3 固定大小块数的联合极限

**定理 24.4（有限频率谱的独立 Poisson 极限）。** 当 $\theta>0$ 与正整数 $J$ 固定、$n\to\infty$ 时，

$$
(C_1,\ldots,C_J)\Rightarrow(P_1,\ldots,P_J),
$$

其中 $P_j$ 相互独立，$P_j$ 服从均值 $\theta/j$ 的 Poisson 分布。

**证明。** 对任意固定 $a_1,\ldots,a_J$，上一个定理中的 $m$ 固定，而

$$
\frac{n^{\underline m}}{(\theta+n-m)^{\overline m}}
=\prod_{k=n-m+1}^n\frac{k}{\theta+k-1}\longrightarrow1.
$$

所以混合阶乘矩逐项趋近所声称的 Poisson 阶乘矩。为保证这些逐项极限真正确定联合分布，下面直接控制生成函数尾部。

令 $L=\max(1,1/\theta)$。对于所有整数 $k\ge1$，$k/(\theta+k-1)\le L$；因此上式的有限样本比值不超过 $L^m$。这个界也适用于 $m>n$ 的零阶乘矩情形。对任意复向量 $(t_1,\ldots,t_J)$，用有限二项展开，

$$
\begin{aligned}
\mathbb E\prod_{j=1}^J(1+t_j)^{C_j}
&=\sum_{a_1,\ldots,a_J\ge0}
\left[\mathbb E\prod_{j=1}^J C_j^{\underline{a_j}}\right]
\prod_{j=1}^J \frac{t_j^{a_j}}{a_j!}.
\end{aligned}
$$

对固定 $n$ 只有有限项非零。各项的绝对值统一不超过

$$
\prod_{j=1}^J
\frac{(L^j\theta|t_j|/j)^{a_j}}{a_j!}.
$$

对所有非负整数指标求和，得到有限值 $\exp(\sum_{j=1}^J L^j\theta|t_j|/j)$，因而可以对级数使用支配收敛。极限生成函数为

$$
\exp\left(\sum_{j=1}^J\frac{\theta}{j}t_j\right).
$$

取 $t_j=e^{iu_j}-1$，这正是独立 Poisson 变量向量的联合特征函数。由 Lévy 连续性定理的多维形式，得所述联合弱收敛。也可对 $[-\pi,\pi]^J$ 上的特征函数作 Fourier 系数提取：对于非负整数向量 $\mathbf c$，

$$
\mathbb P(\mathbf C=\mathbf c)
=(2\pi)^{-J}\int_{[-\pi,\pi]^J}
e^{-i\sum_j c_j u_j}\,
\mathbb E e^{i\sum_j u_j C_j}\,d\mathbf u.
$$

这是将有限整数取值展开后利用整数指数的正交性得到的。特征函数模不超过一，所以支配收敛也直接给每个整数概率趋于独立 Poisson 向量的对应概率；其极限概率和为一，故可由有限盒截断推出弱收敛。这提供了只用有限矩展开和初等积分的另一条完成途径。$\square$

这里固定 $J$ 再令 $n\to\infty$ 是必要条件之一。不能将 $\sum_{j=1}^n jC_j=n$ 的全局约束抛弃，也不能把定理说成所有不断增多的大小类在有限样本上都相互独立。大块和小块通过总标签数耦合，定理只描述任意固定有限个小块大小的极限。

## 习题

<div data-mb-exercise="ch24-ex01">

在 $\theta=1,n=4$ 时，从生成函数精确求 $K_4$ 的质量函数、均值和方差。

</div>

<div data-mb-exercise="ch24-ex02">

固定 $\theta=2$，求 $n=4$ 时 $\mathbb E C_1$ 与 $\mathbb E C_2$。是否等于大样本 Poisson 均值？

</div>

<div data-mb-exercise="ch24-ex03">

当 $\theta=1,n=5$，求 $\mathbb E(C_1 C_2)$ 与 $\mathbb E(C_2^{\underline2})$。再利用均值计算二者的协方差及 $C_2$ 的方差。

</div>

<div data-mb-exercise="ch24-ex04">

固定 $\theta>0$，令 $n\to\infty$。计算 $C_1=0$ 且 $C_2=1$ 的概率极限；说明这个结论为何不能直接解释 $C_j$ 对所有 $j\le n$ 的联合独立。

</div>

<div data-mb-exercise="ch24-ex05">

设 $\theta=3$，以 $Z_n=(K_n-3\log n)/\sqrt{3\log n}$ 作标准化。证明 $Z_n$ 也趋于标准正态分布，并说明其与定理24.2 中精确均值方差标准化的差别。

</div>

[查看习题解答](SOLUTIONS.md#第二十四章)
