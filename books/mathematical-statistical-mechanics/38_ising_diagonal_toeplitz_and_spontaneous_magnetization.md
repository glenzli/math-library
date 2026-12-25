# 第三十八章　两颗相隔很远的自旋，怎样量出自发磁化

前两章从方格 Ising 模型的压强算出了临界比热，但压强在零场并不会告诉我们相距很远的两个格点是否还同向。把两个自旋放在一条对角线上，先取无限格子的平衡态，再让它们分离，是这个问题最早能精确算清的例子之一。特殊之处不在于格子突然成了一条链，而在于这个二维模型的相关函数恰好等于一个沿对角线保持常数的行列式。我们将分别检查这个精确表示、行列式的大尺寸极限，以及为什么这个极限恰好是正相磁化的平方。

## 38.1　两个距离相同的矩阵元相等

在 $\mathbb Z^2$ 上取零外场的近邻铁磁 Ising 模型，水平、竖直的无量纲耦合记为 $K,L>0$。延续第三十六章的临界线，令
$$
 S=\sinh(2K)\sinh(2L),\qquad
 \lambda=S^{-1}.
$$
有序一侧对应 $S>1$，即 $0<\lambda<1$。以第十三章的正边界极限 $\mu^+$ 定义 $C_N(\lambda)=\mu^+(\sigma_{(0,0)}\sigma_{(N,N)})$、$N\ge1$。

**精确表示（引用）。** 零场方格模型在有序侧的对角相关有 Toeplitz 行列式表示
$$
 C_N(\lambda)
    =\det\!\big[a_{i-j}(\lambda)\big]_{0\le i,j<N},\qquad
 a_j(\lambda)=\frac1{2\pi}\int_0^{2\pi}a_\lambda(e^{i\theta})e^{-ij\theta}\,d\theta ,
 \tag{38.1}
$$
其中
$$
 a_\lambda(z)
  =\exp\!\left[\tfrac12\log(1-\lambda z^{-1})-\tfrac12\log(1-\lambda z)\right],
  \qquad |z|=1 .
 \tag{38.2}
$$
两支对数由 $\log(1-w)=-\sum_{n\ge1}w^n/n$ 固定，避免把平方根的符号任选。把横坐标取反会转置这个矩阵，不改行列式。负边界全局翻转全部自旋，乘积 $\sigma_{(0,0)}\sigma_{(N,N)}$ 不变，也给同一相关。式 (38.1) 是额外的可解模型输入，不由压强积分直接推出；可对照 [Montroll、Potts 与 Ward 的相关函数方法](https://research.ibm.com/publications/correlations-and-spontaneous-magnetization-of-the-two-dimensional-ising-model)及 [Tracy 与 Widom 文中第 II 节的对角符号](https://www.math.ucdavis.edu/~tracy/selectedPapers/2010s/CV99.pdf#page=3)。

记 $V=\log a_\lambda$，$V_n$ 使用 (38.1) 的 Fourier 约定。它在包含单位圆的环域 $\lambda<|z|<1/\lambda$ 上解析，而且
$$
 V_0=0,\qquad V_n=\frac{\lambda^n}{2n},\qquad
 V_{-n}=-\frac{\lambda^n}{2n}\quad (n\ge1).
 \tag{38.3}
$$
$|a_\lambda|=1$ 不代表行列式是模长一。有限矩阵只保留了全卷积的一个压缩块；对角线之外耦合的 Fourier 系数仍会留下影响。

## 38.2　极限不是一，而是一项可算的边界常数

我们只需用强 Szegő 极限定理的解析符号版本：若 $V$ 在单位圆的一个环邻域解析，$a=e^V$，则
$$
 \lim_{N\to\infty}e^{-NV_0}\det[a_{i-j}]_{0\le i,j<N}
   =\exp\!\left(\sum_{n=1}^{\infty}nV_nV_{-n}\right).
 \tag{38.4}
$$
这里 $V$ 是全局对数，已排除绕原点的非零绕数。这条强极限定理给的是乘法常数，不只是每格的对数平均；相关的行列式恒等式可见 [Borodin–Okounkov](https://arxiv.org/abs/math/9907165)。

**定理 38.1（有序侧的长程对角相关）。** 对固定 $S>1$，有
$$
 \lim_{N\to\infty}C_N(\lambda)
 = (1-\lambda^2)^{1/4}.
 \tag{38.5}
$$

**证明。** (38.3) 给 $e^{NV_0}=1$，而
$$
 \sum_{n\ge1}nV_nV_{-n}
 =-\frac14\sum_{n\ge1}\frac{\lambda^{2n}}n
 =\frac14\log(1-\lambda^2) .
$$
固定 $0<\lambda<1$ 时该和绝对收敛、$V$ 满足环域解析性，所以 (38.4) 可以直接应用。正是 $V_n,V_{-n}$ 的符号相反，常数从一降为小于一。$\square$

## 38.3　为什么是磁化平方，而不是把相关当作磁化

正边界相 $\mu^+$ 平移不变，因为平移后的 DLR 律同样是随机序的极大律。记 $m_+=\mu^+(\sigma_0)\ge0$，非负性由零场变号和极大性给出。先说明它的尾事件只有概率零、一：若尾事件 $E$ 的概率严格在二者之间，按 $E$ 和 $E^\mathrm c$ 条件化后的两份律仍满足每个有限盒的 DLR 条件。二者的递增局部期望都不超过 $\mu^+$ 的对应值，但加权平均就是 $\mu^+$，故在每个递增局部事件上一律相等。这些事件决定所有有限边际，故两个条件律都等于 $\mu^+$，与条件化后 $E$ 的概率是一或零矛盾。

取 $\mathcal F_R$ 为原点半径 $R$ 的盒外自旋的 $\sigma$-代数。反向鞅收敛和尾平凡性给 $\mathbb E_{\mu^+}[\sigma_0\mid\mathcal F_R]\to m_+$ 于 $L^1$。于是对任何盒外位置 $x$，
$$
 |\mu^+(\sigma_0\sigma_x)-m_+^2|
 \ \le\ \mathbb E_{\mu^+}\bigl|\mathbb E[\sigma_0\mid\mathcal F_R]-m_+\bigr|,
 \tag{38.6}
$$
因为 $\sigma_x$ 在盒外可测、绝对值不超过一。这个界对盒外位置一致，进而 $\lim C_N=m_+^2$。从 (38.5) 取非负平方根即得
$$
 m_+=\bigl(1-S^{-2}\bigr)^{1/8}\qquad(S>1).
 \tag{38.7}
$$
当 $S\downarrow1$，$1-S^{-2}=2(S-1)+O((S-1)^2)$；故正相磁化沿横穿该线的有序侧，按到临界线的参数距离的 $1/8$ 次幂消失。对于正负相等权混合，单点磁化为零而同一个远距离相关不消失，所以仅算相关再取平方根，必须说明选择了哪一种相。到 $\lambda=1$ 时，(38.3) 中的加权 Fourier 和不再收敛，不能把强 Szegő 定理硬套在临界符号上。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　计算符号的正负 Fourier 方向。** 从 (38.2) 得到 (38.3)。若换成 $a_\lambda(z^{-1})$，两个方向的系数怎样变化，为什么最后的行列式和 Szegő 常数都不变？

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　把临界参数换回温度耦合。** 在各向同性的情形 $L=K$，设 $K_c$ 满足 $\sinh(2K_c)=1$。从 (38.7) 求 $m_+$ 随 $K\downarrow K_c$ 的首项，并说明为什么对角长程相关的指数是 $1/4$ 而不是 $1/8$。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　一个格距的相关和无限格距不是一回事。** 在小 $\lambda$ 下，用两条二项式级数求 $C_1(\lambda)$ 到 $\lambda^4$ 项，并比较 (38.5) 到同一阶的展开。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　混合相的连通相关。** 令 $\mu_p=p\mu^++(1-p)\mu^-$，$p\in[0,1]$。在 $S>1$ 时算出它的单点磁化和 $\lim_{N\to\infty}[\mu_p(\sigma_0\sigma_{(N,N)})-\mu_p(\sigma_0)\mu_p(\sigma_{(N,N)})]$。何时后者为零？

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　解析对数在哪个边界失控。** 把 (38.4) 指数中的和截在 $n=M$。若将系数中的 $\lambda$ 先形式上置为 $1$，求 $M\to\infty$ 时该和的主项。它能不能直接得出真正的临界行列式渐近式？

</div>

[查看习题解答](SOLUTIONS.md#第三十八章)
