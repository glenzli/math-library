# 第三十五章　Ewens 循环的 Beta 断棒：先拿走一圈，再分剩下的标号

短圈数随样本变大趋向 Poisson，但最大圈的长度显然不能用「固定长多少」的问题触到。试着先抽一个标号，例如最小标号，再把它所在的一整圈拿走：拿走的比例本身有非退化分布。更意外的是，留下来的置换仍是同一种带权模型，只是标号变少。于是同一操作可以反复做下去，得到一串按发现顺序排列的圈长。这一顺序与从大到小的排序不同；它相当于先问某个点落在哪一圈，然后再问余下点落在哪一圈。计算中 Beta 分布负责每次切走的比例，二项抽样负责有限标号只能按整数分。

## 35.1 含指定标号的一圈

沿用 [Ewens 权重](34_ewens_permutation_weights_and_small_cycle_limits.md)，令 $L_n$ 为含标号 $1$ 的圈长。若 $1\le\ell\le n$，需从其余标号选 $\ell-1$ 个、排成经过 $1$ 的圈，余下标号自由置换，所以

$$
 \Pr(L_n=\ell)
 =\frac{\binom{n-1}{\ell-1}(\ell-1)!\,\theta\,
           \theta^{\overline{n-\ell}}}{\theta^{\overline n}}.
$$

这个分布还有一份方便的抽样解释。取随机比例 $B$，其密度为 $\theta(1-x)^{\theta-1}$（$0<x<1$），即 $\operatorname{Beta}(1,\theta)$。给定 $B$，令 $L_n-1$ 为 $\operatorname{Binomial}(n-1,B)$。积分得

$$
 \binom{n-1}{\ell-1}\theta
 \int_0^1x^{\ell-1}(1-x)^{n-\ell+\theta-1}\,dx
 =\binom{n-1}{\ell-1}
   \frac{\theta\,\Gamma(\ell)\Gamma(n-\ell+\theta)}{\Gamma(n+\theta)}.
$$

由于 $\Gamma(\ell)=(\ell-1)!$ 且升阶乘是 Gamma 比值，这正是上一式。不论 $n$ 为多少，都是同一个 Beta 混合；有限的整数误差来自在给定比例下抽到的标号个数。

## 35.2 每次对余下标号重复同一抽样

给定第一圈的具体标签集合和循环顺序，余下置换的条件权重只差一个固定的 $\theta$ 因子，故余下置换是相应大小的 Ewens 模型。于是从最小剩余标号出发找第二圈，以此类推，按发现顺序把长度记成 $L_{n,1},L_{n,2},\ldots$。没圈可取以后各长度记为零。

**定理。** 归一化长度序列在 $\ell^1$ 中依分布收敛至

$$
 W_i=B_i\prod_{j<i}(1-B_j)\quad(i\ge1),
$$

其中 $B_i$ 独立且皆为 $\operatorname{Beta}(1,\theta)$。总质量 $\sum_i W_i=1$ 几乎处处。按非增顺序重新排列时也有相应的 $\ell^1$ 分布收敛。

**证明。** 用同一列 $B_i$ 耦合所有样本大小；第 $i$ 步若剩 $m\ge1$ 个点，就以独立的第 $i$ 行均匀随机数，把长度抽为 $1+\operatorname{Binomial}(m-1,B_i)$，并扣掉这段长度。这里不同样本大小在同一行都使用同一无限序列的前几项，因此可使用强大数律。第一个比例趋于 $B_1$；若前 $i-1$ 个比例已趋于指定值，则 $m/n$ 趋于 $\prod_{j<i}(1-B_j)>0$，所以该行的 $m-1$ 个独立试验数趋于无穷，切走的剩余比例趋于 $B_i$。归纳可得所有固定坐标几乎处处收敛。

前 $k$ 段切完后的剩余为 $\prod_{i\le k}(1-B_i)$，它单调趋向一个非负极限，期望为 $(\theta/(\theta+1))^k\to0$，故该极限几乎处处为零。因而极限各项和为一，有限样本归一化各项和也为一。对任意精度先截取足够长的前缀，再用坐标收敛，剩下两条非负尾巴的和都可小至任意指定精度。这证明耦合下的 $\ell^1$ 收敛。对非负列，降序重排在 $\ell^1$ 中不扩大距离：有限列两两消去交叉配对可见，把较大项配较大项不会增加绝对差之和；对无限列用有限截断逼近即可。故排名后的收敛同样成立。

发现顺序的极限常记作 $\operatorname{GEM}(\theta)$，排名后的极限称为 Poisson–Dirichlet 分布 $\operatorname{PD}(0,\theta)$。若 $\theta=1$，各 $B_i$ 均匀，正是[均匀置换的断棒模型](22_permutation_cycle_stick_breaking_and_ranked_limit.md)。第一个比例 $B_1$ 一般不是最大的那块。

## 35.3 不用排序即可计算幂和

对 $q>0$，非负性允许逐项求期望，再用独立性：

$$
 \mathbb E\sum_{i\ge1}W_i^q
 =\frac{\mathbb E B^q}{1-\mathbb E(1-B)^q}
 =\frac{\Gamma(q)\Gamma(\theta+1)}{\Gamma(\theta+q)}.
$$

后一等式使用 $\mathbb E(1-B)^q=\theta/(\theta+q)$ 和 Beta 积分给出的 $\mathbb E B^q=\Gamma(q+1)\Gamma(\theta+1)/\Gamma(\theta+q+1)$。这里 $q=1$ 时得一，是总质量的核对；$q=2$ 时得 $1/(1+\theta)$，是两个独立按质量抽样点落在同一块的概率。在有限置换中，两个指定不同标号同圈的概率也恰好为 $1/(1+\theta)$：删除其余标号不会让它们从同圈变成两圈，最后只需看二点置换是一个二圈还是两个一圈。幂和对排名不敏感，所以不用先算最大圈才能得到它。

## 习题

<div data-mb-exercise="ch35-ex01">

在 $\theta=1$ 时用第一圈公式化简 $\Pr(L_n=\ell)$，说明它与均匀 Beta 混合是否一致。

</div>

<div data-mb-exercise="ch35-ex02">

用 Beta 混合求 $L_n$ 的均值和方差，要求写成 $n,\theta$ 的精确公式。

</div>

<div data-mb-exercise="ch35-ex03">

求切完前 $k$ 段后剩余质量的期望，并给出剩余至少为 $\varepsilon>0$ 的一个概率上界。

</div>

<div data-mb-exercise="ch35-ex04">

用删除标号的一致性，求三个指定不同标号同处一圈的精确概率。再用极限幂和公式作比较。

</div>

<div data-mb-exercise="ch35-ex05">

令 $\theta=1$。算出 $\Pr(W_1\le1/4,\ W_2>1/2)$，用它说明发现顺序中的第一段不能当成最大段。

</div>
