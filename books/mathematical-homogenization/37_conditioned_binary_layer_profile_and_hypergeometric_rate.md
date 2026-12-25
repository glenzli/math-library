# 第三十七章　固定整块材料的导热率之后，中间温度仍会怎样偏离直线

上一章证明随机二元层的表观导热率只由高热阻层的总数决定。现在反过来，假设材料的等效导热率已测定，也就是高热阻层总数固定；不同层的排列仍可产生不同的内部温度剖面。条件于总计数以后，前半段的层数分布不再是独立二项法，而是超几何法。本章直接从计数推导其有限样本精确协方差、局部偏差的指数率，以及多段温度剖面上的块率函数。

## 37.1　固定总组成，温度是无放回抽样的部分和

继续使用 $B_i=b+\Delta X_i$，$b,\Delta>0$，独立 $X_i\sim\operatorname{Bernoulli}(p)$，$0<p<1$，并取两端温度差为非零数 $D=u_1-u_0$。条件于 $K_n=k$，$0\le k\le n$；该事件概率正。所有包含恰好 $k$ 个一的序列概率都相同，故条件分布是这些序列上的均匀法，已不含 $p$。记
$$
 \theta_n=k/n,\quad J_m=\sum_{i=1}^m X_i,\quad x_m=m/n,\qquad
 U_m=\frac{u_n(x_m)-u_0}{D}.
$$
由第三十四章无体源解的公式，
$$
 U_m=\frac{b x_m+\Delta J_m/n}{b+\Delta\theta_n}.
 \tag{37.1}
$$
对 $0<m<n$，条件点概率精确为
$$
 \mathbb P(J_m=j\mid K_n=k)
 =\frac{\binom mj\binom{n-m}{k-j}}{\binom nk},
 \quad
 \max(0,k-(n-m))\le j\le\min(m,k).
 \tag{37.2}
$$
分子选择了前 $m$ 和后 $n-m$ 段内各自一的位置数，分母选择全段位置；其他 $j$ 不可能发生。这里固定的不是某个数值附近的温度测量，而是二元模型下精确固定总组成（也就固定等效系数）的条件事件。

**命题 37.1（条件温度桥的均值方差）。** 在上述条件下，
$$
 \mathbb E[U_m\mid K_n=k]=x_m,\qquad
 \operatorname{Var}(U_m\mid K_n=k)
 =\frac{\Delta^2\theta_n(1-\theta_n)x_m(1-x_m)}
            {(b+\Delta\theta_n)^2(n-1)}\quad(n\ge2).
 \tag{37.3}
$$
更一般地，对 $0\le m,l\le n$，
$$
 \operatorname{Cov}(U_m,U_l\mid K_n=k)
 =\frac{\Delta^2\theta_n(1-\theta_n)}
         {(b+\Delta\theta_n)^2(n-1)}
   \left[\min(x_m,x_l)-x_mx_l\right].
 \tag{37.4}
$$

**证明。** 交换性和总和固定给 $\mathbb E[X_i\mid K_n=k]=\theta_n$，$\operatorname{Var}(X_i\mid K_n=k)=\theta_n(1-\theta_n)$。不同坐标的协方差都相等，而 $\operatorname{Var}(\sum X_i\mid K_n=k)=0$，所以不同坐标协方差为 $-\theta_n(1-\theta_n)/(n-1)$。因此两个部分和的协方差为
$\theta_n(1-\theta_n)[n\min(m,l)-ml]/(n-1)$。
代入 (37.1) 的比例给 (37.4)，取 $m=l$ 即方差，期望也由同一比例得出。证毕。

非归一化温度的方差、协方差还需乘 $D^2$。条件固定总热阻以后，空间温度依旧有随机波动，且两端严格零方差；这与第三十四章的桥形极限一致，但 (37.3) 不要求 $n$ 很大。

## 37.2　超几何点概率的大偏差率

记二元熵 $h(q)=-q\log q-(1-q)\log(1-q)$，$0\le q\le1$，以连续延拓定义端点。上一章的类型计数证明还有一个直接的组合推论：对整数 $0\le j\le N$，
$$
 (N+1)^{-1}e^{N h(j/N)}
     \le \binom Nj\le e^{N h(j/N)}\qquad(N\ge1).
 \tag{37.5}
$$
证明是把参数 $j/N$ 的二项法在其众数处的概率界代入；两端的组合数为一，亦成立。

固定极限位置 $x\in(0,1)$ 与总比例 $\theta\in(0,1)$。考虑整数序列 $m_n,k_n,j_n$ 满足 (37.2) 的可行性，且 $m_n/n\to x,k_n/n\to\theta,j_n/n\to z$。可行的极限区域必为
$$
 \max(0,\theta+x-1)\le z\le\min(x,\theta).
$$

**定理 37.2（固定总组成的块率函数）。** 上述点概率的指数极限为
$$
 \lim_{n\to\infty}n^{-1}\log\mathbb P(J_{m_n}=j_n\mid K_n=k_n)
       =-\mathcal J_\theta(x,z),
 \tag{37.6}
$$
其中
$$
 \mathcal J_\theta(x,z)
 =h(\theta)-x h(z/x)
 -(1-x)h((\theta-z)/(1-x)).
 \tag{37.7}
$$
这是关于可行格点序列的精确指数结论，包括极限位于可行区间两端的情形。

**证明。** 对 (37.2) 中的三个组合数应用 (37.5)。每个组合数的对数与相应的熵项只差至多 $\log(n+1)$，故归一化后误差趋零。再由 $x,\theta$ 的取值保证分母 $x,1-x$ 非零，及 $h$ 在闭区间连续，得到 (37.6)。证毕。

二元熵在 $[0,1]$ 严格凹；由于 $x(z/x)+(1-x)((\theta-z)/(1-x))=\theta$，Jensen 给 $\mathcal J_\theta(x,z)\ge0$，等号当且仅当 $z/x=(\theta-z)/(1-x)=\theta$，即 $z_*=x\theta$。

## 37.3　内部温度异常的尺度与典型方差

在 $m_n/n\to x$、$k_n/n\to\theta$ 时，若条件计数 $J_{m_n}/n$ 接近 $z$，则相应归一化温度趋于
$$
 v=\frac{bx+\Delta z}{b+\Delta\theta},
 \qquad
 z=\frac{(b+\Delta\theta)v-bx}{\Delta}.
 \tag{37.8}
$$
这是一一对应的仿射变换。定义温度点率函数 $\mathcal R_\theta(x,v)=\mathcal J_\theta(x,((b+\Delta\theta)v-bx)/\Delta)$ 在可行区间上。典型点为 $v=x$，它是固定温差的均匀材料温度直线。

**命题 37.3（局部二次项与桥方差的匹配）。** 记 $\mu_\theta=b+\Delta\theta$。在 $v=x$ 的邻域，
$$
 \mathcal R_\theta(x,v)
 =\frac{\mu_\theta^2(v-x)^2}
 {2\Delta^2 x(1-x)\theta(1-\theta)}+O(|v-x|^3).
 \tag{37.9}
$$
其二次系数恰为 (37.3) 中 $n\operatorname{Var}(U_{m_n}\mid K_n=k_n)$ 极限值倒数的一半。

**证明。** $z_*=x\theta$ 位于可行区间内部。$h'(q)=\log((1-q)/q)$、$h''(q)=-1/[q(1-q)]$。逐项微分 (37.7)，得 $\partial_z\mathcal J_\theta=-h'(z/x)+h'((\theta-z)/(1-x))$，在 $z_*$ 为零，且
$$
 \partial_z^2\mathcal J_\theta(x,z_*)
 =\frac{1}{x\theta(1-\theta)}+\frac{1}{(1-x)\theta(1-\theta)}
 =\frac{1}{x(1-x)\theta(1-\theta)}.
$$
Taylor 展开，并代入 $z-z_*=\mu_\theta(v-x)/\Delta$，得到 (37.9)。由 (37.3) 直接取极限即得方差对应。证毕。

这里没有从局部二次系数推断全局高斯近似。它只说明条件超几何指数率和有限样本桥方差在相同典型点的局部尺度上吻合。

## 37.4　多个块之间的联合代价与合并

将位置可分为固定个数 $r$ 的紧邻块，第 $\ell$ 块层数 $n_\ell$，其中高热阻层数为 $j_\ell$，满足 $\sum_\ell n_\ell=n,\sum_\ell j_\ell=k$。在总组成条件下，
$$
 \mathbb P((j_1,\ldots,j_r)\mid K_n=k)
       =\frac{\prod_{\ell=1}^r\binom{n_\ell}{j_\ell}}{\binom nk}.
$$
若 $n_\ell/n\to x_\ell>0$、$j_\ell/n\to z_\ell\in[0,x_\ell]$、$\sum x_\ell=1,\sum z_\ell=\theta$，则对可行格点序列，同 (37.6) 的证明得指数率
$$
 \mathcal J_\theta(\boldsymbol x,\boldsymbol z)
 =h(\theta)-\sum_{\ell=1}^r x_\ell h(z_\ell/x_\ell).
 \tag{37.10}
$$
它是非负，且仅当每块的高阻比例 $z_\ell/x_\ell$ 均等于 $\theta$ 时为零。

**命题 37.4（分区合并与无条件概率的分解）。** 若将相邻两块合并，令合并的长度、计数分别等于两块之和，则 (37.10) 不增。另一方面，无条件观察这些块的高阻计数，联合大偏差率等于
$$
 d(\theta\mid p)+\mathcal J_\theta(\boldsymbol x,\boldsymbol z)
 =\sum_{\ell=1}^r x_\ell\,d(z_\ell/x_\ell\mid p).
 \tag{37.11}
$$

**证明。** 合并后比例是两块比例的长度加权平均；$h$ 的凹性使合并后的单个加权熵项不小于原两个项之和，故率不增。对于第二个结论，联合点概率等于总组成点概率乘给定总组成的各块条件点概率。分别使用定理36.1 和 (37.10) 的组合数极限，率函数相加。展开 $d(q\mid p)=-h(q)-q\log p-(1-q)\log(1-p)$，由 $\sum x_\ell(z_\ell/x_\ell)=\theta$ 得 (37.11) 的右侧。证毕。

可见总导热率异常与固定总导热率下的空间异常，是两种可分辨的指数代价。分得越细，就要求越多空间信息，不能仅靠给定一个有效系数判断内部温度异常的概率。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 在 $n=4,k=2,m=2,b=1,\Delta=2$ 且 $D=1,u_0=0$ 时，枚举条件中点温度的三个取值及概率，核对 (37.3)。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 证明在 $k=0$ 或 $k=n$ 时，无体源温度剖面的条件方差在全区间为零，并解释这一点与 (37.3) 的端点比例相符。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 若 $x=\theta=1/2,z=0$，求 (37.7) 的率，并在 $n$ 偶数、$m=k=n/2,j=0$ 的模型中用 (37.2) 直接核对该率。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 对 $b=1,\Delta=2,\theta=1/2,x=1/2$，求归一化温度的可行区间及条件方差的 $n$ 倍极限，再核对 (37.9) 的二次系数。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 设三块长度比例为 $x_1=x_2=1/4,x_3=1/2$，每块的高阻比例分别为 $0,1,1/2$。求 $\theta$ 及三块条件率 (37.10)，合并前两块后计算新率，并解释两率的差异。

</div>
