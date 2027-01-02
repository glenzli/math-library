# 第一百一十四章　维数无关高斯集中与平方运输熵不等式的等价性

平方运输熵条件的一个显著优势是能在独立积空间中保持常数。它可用于取得距离半数质量集合很远的事件的概率界。下面再证明反向：如果所有积维数上的这种集中都以同一个高斯指数成立，那么单坐标测度实际上必须满足平方运输熵条件。其核心是经验测度把积空间几何转化为 Wasserstein 几何。

## 114.1 从运输熵到两个集合的距离

设 $(K,d)$ 为紧度量空间，$\mu$ 满足第113章的 $T_2(C)$。对 $\mu(A)>0$ 的 Borel 集合 $A$，记条件概率 $\mu_A=\mu(\cdot\cap A)/\mu(A)$，则
$$
H(\mu_A|\mu)=\log(1/\mu(A)).
$$
这是因为密度在 $A$ 上等于 $1/\mu(A)$，其他区域为零。对另一正概率集合 $B$，以 $d(A,B)=\inf_{x\in A,y\in B}d(x,y)$ 表示集合距离。每个 $\mu_A,\mu_B$ 的耦合几乎处处由点对 $(x,y)\in A\times B$ 构成，所以
$$
d(A,B)\le W_2(\mu_A,\mu_B).
$$
利用第79章 $W_2$ 的三角不等式与两次 $T_2(C)$ 得
$$
\boxed{d(A,B)\le\sqrt{2C\log(1/\mu(A))}+\sqrt{2C\log(1/\mu(B))}.}
$$
特别，若 $\mu(A)\ge1/2$，令 $B_r=\{x:d(x,A)\ge r\}$（$r>0$，距离到任意非空集合是连续的 1-Lipschitz 函数）。若 $B_r$ 正概率，则上式给
$$
\mu(B_r)\le\exp\left(-\frac{(r-\sqrt{2C\log2})_+^2}{2C}\right),
$$
零概率时同样成立。这里关于半数集合的距离界含固定平移 $\sqrt{2C\log2}$，没有未经证明地把它去掉。在 $r\le\sqrt{2C\log2}$ 时界只是平凡的一。

## 114.2 对所有积维数统一的浓缩

令 $\mu^n=\mu^{\otimes n}$，在 $K^n$ 上采用平方和距离
$$
d_n(X,Y)=\left(\sum_{i=1}^n d(x_i,y_i)^2\right)^{1/2}.
$$
第113章直接张量化给每个 $\mu^n$ 都满足相同的 $T_2(C)$。于是对每个维数 $n$、每个 $\mu^n(A)\ge1/2$ 的 Borel 集合 $A$ 及每个 $r>0$，
$$
\boxed{\mu^n\{X:d_n(X,A)\ge r\}\le
\exp\left(-\frac{(r-\sqrt{2C\log2})_+^2}{2C}\right).}
$$
这就是维数无关的 Gaussian 型集合集中：距离没有额外除以 $\sqrt n$，而常数不随维数增加。

例如每个因子是第112章满足平方运输熵的曲率测度，则可直接取得上述统一界。对于任意 1-Lipschitz 函数 $g:K^n\to\mathbb R$，因为 $T_2(C)$ 蕴涵 $T_1(C)$，第113章还有均值周围界 $2e^{-r^2/(2C)}$。但单因子的普通 Lipschitz 界不能简单替代积空间条件，维数无关的前提是所有积维数上的平方和距离保持同一高斯场。

## 114.3 反向的两个高概率集合构造

现在只假设存在常数 $C>0$、$a\ge0$、$b\ge1$ 足够固定，使所有积维数 $n$、所有 $\mu^n(A)\ge1/2$ 的集合以及 $r>0$ 满足
$$
\mu^n\{X:d_n(X,A)\ge r\}\le b\exp\left(-\frac{(r-a)_+^2}{2C}\right).
$$
我们将证明 $\mu$ 满足 $T_2(C)$，即便集中界有前置因子 $b$ 和常量平移 $a$。结论只依赖高斯尾的二次首项。

对 $X=(x_1,\ldots,x_n)$，记经验概率
$$
L_n(X)=\frac1n\sum_{i=1}^n\delta_{x_i}.
$$
一个具体坐标的配对耦合 $\frac1n\sum_i\delta_{(x_i,y_i)}$ 告诉我们
$$
W_2(L_n(X),L_n(Y))^2\le\frac1n\sum_i d(x_i,y_i)^2
=\frac{d_n(X,Y)^2}{n}.
$$
经验概率到任意固定概率的 $W_2$ 距离因此是关于 $d_n$ 的 $1/\sqrt n$-Lipschitz 函数。特别相关集合为 Borel。

给任意 $H=H(\nu|\mu)<\infty$ 的概率 $\nu$（其余情形目标自动成立），记 $W=W_2(\nu,\mu)$。若 $W=0$ 已完成所需不等式。否则选 $0<\epsilon<W/2$，定义典型集合
$$
A_n=\{X:W_2(L_n(X),\mu)\le\epsilon\},\qquad
B_n^0=\{X:W_2(L_n(X),\nu)\le\epsilon\}.
$$
第85章的经验 Wasserstein 相合性在紧度量空间给在 $\mu$ 及 $\nu$ 的独立样本下分别几乎处处收敛，所以 $\mu^n(A_n)\to1$、$\nu^n(B_n^0)\to1$。这里的 a.s. 是各自无限独立样本上命题，因而也推出对应有限维概率趋一。特别大 $n$ 时 $\mu^n(A_n)\ge1/2$。

为了把第二个典型集合的 $\nu^n$ 概率转换成 $\mu^n$ 概率，还要控制密度代价。取 $r=d\nu/d\mu$ 的 Borel 代表，可按零值和有限值定义；在 $\nu$ 几乎处处 $0<r<\infty$，且
$$
\int\log r\,d\nu=H.
$$
它绝对可积：正部因有限熵与负部有界而有限；负部积分 $\int_{r<1}(-r\log r)d\mu\le1/e$。因此可在 $\nu^n$ 样本下应用强大数定律。给 $\delta>0$，定义
$$
B_n=B_n^0\cap\left\{X:\ 0<r(x_i)<\infty\ \forall i,\quad
\sum_i\log r(x_i)\le n(H+\delta)\right\}.
$$
由经验相合性及大数定律，$\nu^n(B_n)\to1$。在该集合上，乘积 Radon–Nikodym 密度 $\prod_i r(x_i)$ 至多 $e^{n(H+\delta)}$，所以
$$
\boxed{\mu^n(B_n)\ge e^{-n(H+\delta)}\nu^n(B_n).}
$$
这一步给出指数概率的下界，并非把 $\nu^n$ 下的高概率集合直接误认为 $\mu^n$ 下也高概率。

## 114.4 比较典型集合距离并取指数率

对 $X\in B_n,Y\in A_n$，用 Wasserstein 三角不等式和坐标耦合，
$$
W\le W_2(\nu,L_n(X))+W_2(L_n(X),L_n(Y))+W_2(L_n(Y),\mu)
\le2\epsilon+\frac{d_n(X,Y)}{\sqrt n}.
$$
于是 $d_n(X,A_n)\ge\sqrt n(W-2\epsilon)$。由统一集中假设（大 $n$ 时 $A_n$ 正好满足半数条件），
$$
\mu^n(B_n)\le b\exp\left(-\frac{(\sqrt n(W-2\epsilon)-a)_+^2}{2C}\right).
$$
与上节下界合并、取对数除以 $n$，得到
$$
\frac{(\sqrt n(W-2\epsilon)-a)_+^2}{2Cn}
\le H+\delta+\frac{\log b-\log\nu^n(B_n)}{n}.
$$
因为 $W-2\epsilon>0$，左侧趋向 $(W-2\epsilon)^2/(2C)$，而 $\nu^n(B_n)\to1$，右侧趋向 $H+\delta$。先令 $n\to\infty$，再令 $\epsilon,\delta\downarrow0$，便得
$$
\boxed{W_2(\nu,\mu)^2\le2C H(\nu|\mu).}
$$
这证明了反向。正反两个方向合起来说明在紧度量空间上，$T_2(C)$ 等价于上述有固定前置因子及平移、有相同二次高斯系数的所有积维数集合集中。这类刻画通常称为维数无关集中与平方运输熵的等价定理。本章证明没有要求密度光滑、空间连通或具有微分结构；紧性用来直接获得经验相合性并避免无界距离造成的技术问题。

## 114.5 两点空间的具体积维数反例

第113章说明均匀两点概率满足 $T_1(1/4)$ 却不满足任何有限常数的 $T_2$。因此它必不具有上一节的统一平方和距离集中。也可直接观察这个失败的尺度。令 $K=\{0,1\}$、$\mu$ 为均匀概率，$S_n(X)=\sum_i x_i$，对偶数 $n$ 取
$$
A_n=\{X:S_n(X)\le n/2\}.
$$
由二项分布对称性，$\mu^n(A_n)\ge1/2$。平方和距离的平方恰是 Hamming 不同坐标的个数。如果 $S_n(X)>n/2$，要到达 $A_n$ 至少翻转 $S_n(X)-n/2$ 个一变为零，且翻这些坐标足够。因此
$$
d_n(X,A_n)=\sqrt{(S_n(X)-n/2)_+}.
$$
二项中心极限定理给 $(S_n-n/2)/(\sqrt n/2)\Rightarrow N(0,1)$；例如 $S_n-n/2\ge\sqrt n/2$ 的事件概率趋向 $\mathbb P\{G\ge1\}>0$（$G$ 标准正态）。在该事件上 $d_n(X,A_n)\ge n^{1/4}/\sqrt2$。若假定有统一高斯集中，则对此半数集合取 $r=n^{1/4}/\sqrt2$，右边趋于零，矛盾。因此失败具有清楚的 $n^{1/4}$ 距离涨落尺度。这里没有与一次运输熵矛盾：一次运输距离对应的逐坐标相加几何，并不等于该积空间的平方和距离。

## 习题

<div data-mb-exercise="ch114-ex01">

求条件概率相对熵，证明平方运输熵推出两集合距离上界，并推导半数集合的平移高斯尾界。

</div>
<div data-mb-exercise="ch114-ex02">

证明所有独立积维数上拥有同一个平方和距离集中常数，并证明经验概率从积空间到 Wasserstein 空间的 Lipschitz 界。

</div>
<div data-mb-exercise="ch114-ex03">

在有限相对熵下构造两类经验典型集合，特别证明对数密度绝对可积及 $\mu^n(B_n)$ 的指数下界。

</div>
<div data-mb-exercise="ch114-ex04">

用典型集合距离和统一集中上界，完整证明反向平方运输熵不等式；解释为何固定系数 $a,b$ 在极限中消失。

</div>
<div data-mb-exercise="ch114-ex05">

对均匀两点积概率和半数 Hamming 重量集合，精确计算到集合的平方和距离，并用中心极限定理证明维数无关集中不可能成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
