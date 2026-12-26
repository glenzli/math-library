# 第三章　保留两边的计数，随机重配会怎样

两列评分各有四个零、四个一，观察到三处共同为一。仅看当前的表，Cohen κ 是二分之一。若把第二列打乱而保留同样的四个一，还会有多少种配对达到至少这么大的值？现在随机的是位置配对，两列各档出现的次数都固定。于是 κ 的分母也是固定的，原来四格表中唯一能变化的交叠数足以决定全部可能结果，以及每种结果在这个随机规则下的概率。

## 3.1　位置排列如何给出超几何交叠

固定第一列 $x_1,\ldots,x_n$ 与第二列 $y_1,\ldots,y_n$，令 $\pi$ 为 $n$ 个位置的均匀随机排列。新配对为 $(x_i,y_{\pi(i)})$。第二列有并列值时，仍是在带编号的位置上均匀抽排列。每种不同的值序列对应相同数目的带编号排列，因为相同数值内部可任意交换位置。

在二元时，$a$ 与 $b$ 分别是两列中标签一的次数。$b$ 个一落在哪 $b$ 个位置是均匀的。若用 $H$ 表示共同为一的随机计数，则

$$
\Pr(H=h)=\frac{\binom a h\binom{n-a}{b-h}}{\binom n b},
\qquad
\max(0,a+b-n)\le h\le\min(a,b).
\tag{3.1}
$$

式中的 $h$ 取整数。分子在第一列的一的位置中挑选 $h$ 个，再在其余位置中挑选 $b-h$ 个，因此式 (3.1) 是《代数统计》第一章 §1.3 固定边际计数律在此模型中的交叠表示。原始表的 $\kappa$ 随 $h$ 按式 (1.1) 严格递增，所以在 $d>0$ 时可按 $h$ 的尾部直接求 $\kappa$ 的上尾。

## 3.2　二元交叠与 κ 的矩

**命题 3.1（二元固定边际的均值与方差）** 在上述随机排列中，$n\ge2$ 时有

$$
\mathbb E H=\frac{ab}{n},\qquad
\operatorname{Var}(H)=\frac{ab(n-a)(n-b)}{n^2(n-1)}.
$$

若 $d=\alpha+\beta-2\alpha\beta>0$，则

$$
\mathbb E\kappa=0,\qquad
\operatorname{Var}(\kappa)
=\frac{4\alpha(1-\alpha)\beta(1-\beta)}{(n-1)d^2}.
\tag{3.2}
$$

**证明。** 只考虑第一列为一的 $a$ 个位置。令 $I_i$ 为其中一个位置收到第二列的一的指示量。每个位置的概率均为 $\beta=b/n$，故 $\mathbb E H=a\beta$。对两个不同位置，同时收到一的概率为 $b(b-1)/(n(n-1))$。两位置指示量的协方差因此为

$$
\frac{b(b-1)}{n(n-1)}-\beta^2=-\frac{\beta(1-\beta)}{n-1}.
$$

平方展开 $H=\sum_i I_i$ 的方差，得到

$$
\operatorname{Var}(H)=a\beta(1-\beta)
-\frac{a(a-1)}{n-1}\beta(1-\beta)
=\frac{a(n-a)\beta(1-\beta)}{n-1}.
$$

即所述公式。再将 $H/n$ 代作式 (1.1) 中的 $\gamma$，用仿射变换的均值与方差公式，得到式 (3.2)。∎

**例 3.2（八个位置的精确尾概率）** 取 $n=8,a=b=4$。五种 $h=0,1,2,3,4$ 在式 (3.1) 的分子依次是 $1,16,36,16,1$，公共分母是 $70$。这时 $d=1/2$、$\kappa=h/2-1$。若观察到 $h=3$，则 $\kappa=1/2$。排列模型下，以大的一致性为方向的一侧尾概率为

$$
\Pr(\kappa\ge1/2)=\Pr(H\ge3)=\frac{17}{70}.
$$

若事先规定用绝对值衡量两个方向的偏离，则 $\Pr(|\kappa|\ge1/2)=34/70=17/35$。这张表的两侧形状恰好对称，一般固定边际下应分别按实际选定的尾部求和。

## 3.3　有序平方分歧的精确排列矩

对于第二章的有序评分，均值、方差和 $D_e$ 在排列下固定，变化的是配对协方差。用中心化值 $u_i=x_i-\mu_x$、$v_j=y_j-\mu_y$ 写成

$$
C_\pi=\frac1n\sum_i u_i v_{\pi(i)},\qquad
\kappa_2(\pi)=\frac{2C_\pi}{D_e}\qquad(D_e>0).
$$

**定理 3.3（有序二次权的精确排列矩）** 在均匀位置排列下，若 $n\ge2$，则

$$
\mathbb E C_\pi=0,\qquad
\operatorname{Var}(C_\pi)=\frac{\sigma_x^2\sigma_y^2}{n-1}.
$$

如果还满足 $D_e>0$，则 $\mathbb E\kappa_2=0$，且
$\operatorname{Var}(\kappa_2)=4\sigma_x^2\sigma_y^2/((n-1)D_e^2)$。

**证明。** 每个 $\pi(i)$ 都均匀遍历 $1,\ldots,n$，故 $\mathbb E v_{\pi(i)}=0$、$\mathbb E v_{\pi(i)}^2=\sigma_y^2$。对 $i\ne j$，$(\pi(i),\pi(j))$ 均匀遍历所有有序的不同位置对，所以

$$
\mathbb E[v_{\pi(i)}v_{\pi(j)}]
=\frac{(\sum_k v_k)^2-\sum_k v_k^2}{n(n-1)}
=-\frac{\sigma_y^2}{n-1}.
$$

因此 $C_\pi$ 的均值为零。展开平方，利用 $\sum_i u_i=0$、$\sum_i u_i^2=n\sigma_x^2$，

$$
\mathbb E[C_\pi^2]
=\frac{\sigma_y^2}{n^2}\left(
\sum_i u_i^2-\frac{\sum_{i\ne j}u_i u_j}{n-1}\right)
=\frac{\sigma_x^2\sigma_y^2}{n-1}.
$$

乘以 $2/D_e$ 得到 $\kappa_2$ 的结论。此计算按位置进行，故出现相同评分时公式仍成立。∎

在 $0,1$ 编码下，$\sigma_x^2=\alpha(1-\alpha)$、$\sigma_y^2=\beta(1-\beta)$ 且 $D_e=d$，所以上述方差化为式 (3.2)。若 $n=1$，只有一个位置排列，凡可定义的 $\kappa_2$ 都恒为零，此时直接处理即可。

**例 3.4（有序排列的离散分布）** 取 $x=y=(0,1,2)$。六个排列给出 $\kappa_2=-1,-1/2,1/2,1$，重数依次为 $1,2,2,1$。可用中心化序列 $(-1,0,1)$ 直接算内积，除以三后得到协方差，再乘 $2/D_e=3/2$。这一分布的均值为零，方差为 $(2+4/4)/6=1/2$，与定理 3.3 一致。例如以 $1/2$ 为阈值，上尾概率是 $3/6$，而以 $1$ 为阈值时是 $1/6$。

## 习题

<div data-mb-exercise="rater-permutation-small-fiber">

**练习 3.1** 令 $n=6,a=2,b=3$。列出随机交叠 $H$ 的分布与对应的 $\kappa$ 值。若观察到 $H=2$，求用 $\kappa$ 向上比较的一侧尾概率。

</div>

<div data-mb-exercise="rater-permutation-mean-variance">

**练习 3.2** 取 $n=10,a=b=2$。用命题 3.1 分别求 $H$ 与 $\kappa$ 的均值和方差。再解释为什么任意相同且非退化的二元边际在此模型中都有 $\operatorname{Var}(\kappa)=1/(n-1)$。

</div>

<div data-mb-exercise="rater-permutation-asymmetric-tails">

**练习 3.3** 令 $n=5,a=1,b=2$。列出 $\kappa$ 的全部值与概率。观察到 $H=1$ 时，分别求上尾与以 $|\kappa|$ 为准的两侧尾概率，并比较两侧尾与上尾的两倍。

</div>

<div data-mb-exercise="rater-permutation-tied-ordinal">

**练习 3.4** 令 $x=(0,1,2)$，第二列的多重集合为 $(0,0,2)$。根据第二列的唯一一个二落在哪个位置列出可能的 $\kappa_2$ 及其概率。由列表与定理 3.3 两种方式计算方差。

</div>

<div data-mb-exercise="rater-permutation-degenerate-baseline">

**练习 3.5** 在第一列为常数 $c$ 时，分别讨论第二列全为 $c$，以及第二列至少有一项不等于 $c$ 的情形。求所有可定义的 $\kappa_2$ 的排列分布。说明 $n=1$ 时如何直接判断。

</div>
