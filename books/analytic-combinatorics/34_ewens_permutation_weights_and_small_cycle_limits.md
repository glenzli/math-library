# 第三十四章　Ewens 置换的循环权重：新开一圈，还是插进原来的一圈

均匀随机置换本身就有不同长短的循环，但如果想让循环多一点，给每个大循环更大的权重并不是同一件事。Ewens 模型只按循环个数乘权：同样长的一圈和短的一圈，都为权重贡献一个相同的因子。这条设计使得添进一个新标号时有一个非常简单的选择：要么作为单点新开一圈，要么插入某个旧标号之后。用这项选择可以直接看出总圈数的波动；对于指定长度的短圈，则应改用「先挑出要标记的圈，再让余下标号自行回填」的计数。

## 34.1 正规化常数从插入一步读出

固定 $\theta>0$。对 $n$ 点置换 $\sigma$，记 $K(\sigma)$ 为其循环数，赋权 $\theta^{K(\sigma)}$。设总权 $Z_n$，并约定空置换权为一。给定 $n$ 点的旧置换，添入标号 $n+1$ 得到的所有反向延伸恰有两类：

- 若新标号自成一圈，其权是旧权的 $\theta$ 倍；
- 若插在一个旧标号之后，则有 $n$ 个不同位置，圈数不变，权不变。

所谓插在 $i$ 之后，即把旧的箭头 $i\mapsto\sigma(i)$ 改为 $i\mapsto n+1\mapsto\sigma(i)$。删除新标号会唯一恢复旧置换和插入方式，所以

$$
 Z_{n+1}=(\theta+n)Z_n,\qquad
 Z_n=\theta^{\overline n}:=\prod_{j=0}^{n-1}(\theta+j).
$$

用 $Z_n$ 正规化即得 Ewens 置换。对一个已知的旧置换，以概率 $\theta/(\theta+n)$ 新开一圈，以概率 $1/(\theta+n)$ 各选一个旧插入位置，会恰好得到新的正规化分布；于是删掉最后一个标号时，分布也精确回到原来那一阶。由于这样的分布在每个标号置换下不变，删除任意指定标号并重新编号也有同样的一致性。$\theta=1$ 时 $Z_n=n!$，回到均匀分布。

## 34.2 总圈数是独立 Bernoulli 变量的和

可以在每个插入时刻用独立随机数决定是否新开一圈，再在不新增的情形随机挑位置。故总圈数 $K_n=\sum_{i=1}^n X_i$，其中 $X_i$ 互相独立，且

$$
 \Pr(X_i=1)=p_i=\frac{\theta}{\theta+i-1}.
$$

因此 $\mathbb E K_n=\sum p_i$、$\operatorname{Var}K_n=\sum p_i(1-p_i)$。对固定 $\theta$，有 $p_i=\theta/i+O_\theta(i^{-2})$ 且 $\sum p_i^2$ 有界；均值和方差都等于 $\theta\log n+O_\theta(1)$。这给出中心极限定理：

$$
 \frac{K_n-\theta\log n}{\sqrt{\theta\log n}}
 \ \Longrightarrow\ N(0,1).
$$

理由是 $|X_i-p_i|\le1$，于是中心化变量的三阶绝对矩至多是其方差。将其加总并除以总标准差的三次方，所得至多 $1/\sqrt{\operatorname{Var}K_n}\to0$，符合 Lyapunov 条件。最后将精确均值、标准差换成上述渐近值，不改变极限。这里只对总循环数做了独立分解，不能由此声称有限 $n$ 下不同长度的圈数独立。

## 34.3 短圈数的混合阶乘矩

记 $C_j$ 为长度恰为 $j$ 的圈数。设 $k_1,\ldots,k_b$ 是非负整数，$s=\sum_{j=1}^b j k_j$。用 $(x)_{\underline k}=x(x-1)\cdots(x-k+1)$ 表示降阶乘。若 $s\le n$，则

$$
 \mathbb E\prod_{j=1}^b(C_j)_{\underline{k_j}}
 =\left(\prod_{j=1}^b(\theta/j)^{k_j}\right)
   \frac{n^{\underline s}\,\theta^{\overline{n-s}}}{\theta^{\overline n}}.
$$

若 $s>n$，期望为零，因为根本放不下这么多个互不相交的标记圈。公式的证明是：按照各长度的标记次序，挑出互不相交的圈。先排出 $s$ 个不同标号，再把每组 $j$ 个标号的循环起点忘掉，故有 $n^{\underline s}/\prod_j j^{k_j}$ 种。每个所挑圈贡献权 $\theta$，余下标号的置换总权是 $Z_{n-s}$。除以 $Z_n$，即得上式。

固定 $s$ 时，最后的比值是 $\prod_{i=0}^{s-1}(n-i)/(n+\theta-1-i)\to1$。因此固定 $b$ 时 $(C_1,\ldots,C_b)$ 的极限是平均分别为 $\theta,\theta/2,\ldots,\theta/b$ 的独立 Poisson 变量。说明为什么这些阶乘矩足以推出分布：一阶矩给紧性，短圈总数 $C_1+\cdots+C_b$ 的任意固定阶矩都有统一界，所以每个所需阶数的混合乘积可用更高一阶的矩保证一致可积。记子列极限为 $(Y_1,\ldots,Y_b)$，它的阶乘矩遂等于上述极限。对 $t_j\ge1$ 把 $\prod_jt_j^{Y_j}$ 按 $(t_j-1)$ 展开，再用非负项逐项求期望，极限分布的生成函数为 $\exp(\sum_j(\theta/j)(t_j-1))$。它在 $t_j=1$ 周围有指数矩，唯一确定分布，正是独立 Poisson 的生成函数。这把[均匀置换的短圈计算](07_permutation_cycles_and_poisson_limits.md)扩展到了整条权重族。

## 习题

<div data-mb-exercise="ch34-ex01">

求 $n=3$ 时 $K_3=1,2,3$ 的概率，并说明三者加起来为何恰为一。

</div>

<div data-mb-exercise="ch34-ex02">

当 $\theta=2$，把 $\mathbb E K_n$ 与 $\operatorname{Var}K_n$ 写成调和和与平方倒数和，不只写渐近式。

</div>

<div data-mb-exercise="ch34-ex03">

用短圈极限给出没有固定点的概率极限。再把 $\Pr(C_1=0)$ 写成一个使用有限阶乘矩的容斥和。

</div>

<div data-mb-exercise="ch34-ex04">

设 $n\ge3$。由混合阶乘矩公式求 $\operatorname{Cov}(C_1,C_2)$ 的符号随 $\theta$ 的变化；说明为零的情形并不等于一般的有限独立性。

</div>

<div data-mb-exercise="ch34-ex05">

对固定 $\theta>0$，求「恰有一个固定点，且没有二圈」的极限概率。为什么不能把同一个乘积公式直接当作每个有限 $n$ 的精确概率？

</div>
