# 第六十四章　布尔函数的影响度、噪声稳定性与 Tribes 例子

在布尔立方体的 Fourier 展开中，每个频率对应一个坐标子集。局部改变一个坐标时，哪些频率会受到影响？若同时独立地随机翻转多个坐标，函数值保留原状态的概率又怎样由 Fourier 能量决定？下面将坐标影响度和噪声稳定性精确写成频率能量的和，并构造一类分块函数（Tribes），使所有单坐标的影响度都很小而函数方差仍然不消失。这为下一章的 KKL 型下界提供直接的例子。

## 64.1 坐标影响度的频谱公式

在 $\Omega_n=\{-1,1\}^n$ 上取均匀概率测度，沿用第62章的字符 $\chi_S(x)=\prod_{i\in S}x_i$ 及 Fourier 展开 $f=\sum_S\widehat f(S)\chi_S$。本章函数取值于 $\{-1,1\}$。令 $x^{(i)}$ 表示翻转第 $i$ 个坐标后的点。第 $i$ 个坐标的影响度定义为

$$
I_i(f)=\mathbb P(f(x)\ne f(x^{(i)})),\qquad I(f)=\sum_{i=1}^n I_i(f).
$$

以第63章的差分算子 $D_i f(x)=(f(x)-f(x^{(i)}))/2$ 表示，当两值相同时 $D_i f=0$，否则为 $\pm1$，所以 $I_i(f)=\mathbb E(D_i f)^2$。因 $D_i\chi_S=\chi_S$ 若 $i\in S$、否则为零，由 Parseval，

$$
I_i(f)=\sum_{S\ni i}|\widehat f(S)|^2,\qquad
I(f)=\sum_S |S|\,|\widehat f(S)|^2.
$$

又因 $f^2=1$，有 $\sum_S|\widehat f(S)|^2=1$，且 $\widehat f(\varnothing)=\mathbb E f$。因此

$$
\operatorname{Var}(f)=1-(\mathbb E f)^2
=\sum_{S\ne\varnothing}|\widehat f(S)|^2\le I(f).
$$

这就是此类布尔函数的 Poincaré 不等式。若其方差不小，总影响度就不能完全消失，但这本身没有给出某个单坐标应当具有多大的影响度。

## 64.2 噪声稳定性的精确展开

固定 $0\le\rho\le1$。先均匀选取 $x\in\Omega_n$，再取独立的 $\eta_i\in\{-1,1\}$，满足 $\mathbb E\eta_i=\rho$，令 $y_i=x_i\eta_i$。单坐标被翻转的概率是 $(1-\rho)/2$，且 $y$ 的边缘分布仍均匀。定义

$$
\operatorname{Stab}_\rho(f)=\mathbb E[f(x)f(y)],\qquad
\operatorname{NS}_\rho(f)=\mathbb P(f(x)\ne f(y)).
$$

由条件期望定义，$\mathbb E[f(y)\mid x]=T_\rho f(x)$ 是第62章的噪声算子。故

$$
\operatorname{Stab}_\rho(f)=\langle f,T_\rho f\rangle
=\sum_S\rho^{|S|}|\widehat f(S)|^2.
$$

注意两值均为 $\pm1$，其乘积在不同值时恰为负一，所以

$$
\operatorname{NS}_\rho(f)=\frac{1-\operatorname{Stab}_\rho(f)}2
=\frac12\sum_{S\ne\varnothing}(1-\rho^{|S|})|\widehat f(S)|^2.
$$

该命名沿用相关参数 $\rho$，而不是直接用翻转概率作下标。对 $0\le\rho\le1$，$1-\rho^k=(1-\rho)\sum_{j=0}^{k-1}\rho^j\le k(1-\rho)$，且当 $k\ge1$ 时 $1-\rho^k\ge1-\rho$，因而

$$
\frac{1-\rho}{2}\operatorname{Var}(f)
\le\operatorname{NS}_\rho(f)\le\frac{1-\rho}{2} I(f).
$$

作为精确的小噪声信息，由有限和直接求导，

$$
\left.\frac{d}{d\rho}\operatorname{Stab}_\rho(f)\right|_{\rho=1}=I(f).
$$

也就是说，当翻转概率趋于零时，噪声敏感概率关于该翻转概率的一阶变化率等于总影响度。

## 64.3 两个频谱对比例子

对 $f(x)=x_1$，Fourier 能量集中于单元素子集 $\{1\}$。因此 $I_1=1$、其他影响度为零、总影响度一，$\operatorname{Stab}_\rho(f)=\rho$，$\operatorname{NS}_\rho(f)=(1-\rho)/2$。

对奇偶函数 $g(x)=x_1\cdots x_n$，能量集中于最高次数子集，所有 $I_i=1$，总影响度为 $n$。稳定性为 $\rho^n$，敏感性为 $(1-\rho^n)/2$。两函数的均值都为零、方差都为一，却有完全不同的噪声稳定性：对每个固定 $\rho\in[0,1)$，后一个随维数增加而趋向零相关，而前一个与维数完全无关。这是频率支撑在噪声作用下差异的最简单例子。

## 64.4 分块函数 Tribes 的影响度

令 $n=mk$，将坐标分成 $m$ 个互不相交的长度 $k$ 的块。定义 $f=1$ 当且仅当至少一个块中全部坐标为一，否则 $f=-1$。记 $a=2^{-k}$，则单块全为一的概率为 $a$，各块独立。因此

$$
\mathbb P(f=-1)=(1-a)^m,\quad
\mathbb E f=1-2(1-a)^m,\quad
\operatorname{Var}(f)=4(1-a)^m[1-(1-a)^m].
$$

对于坐标 $i$，翻转它改变 $f$ 当且仅当其所在块的其他 $k-1$ 个坐标全为一，且其他 $m-1$ 个块均不全为一。这样的条件与第 $i$ 个坐标本身无关；它由零和一两种翻转方向产生的概率已经包含在同一事件内，不应再乘一个 $1/2$。故

$$
I_i(f)=2^{1-k}(1-2^{-k})^{m-1},\qquad
I(f)=mk\, 2^{1-k}(1-2^{-k})^{m-1}.
$$

取 $m=2^k$，则 $n=k2^k$。当 $k\to\infty$，$(1-2^{-k})^{2^k}\to e^{-1}$，所以方差趋于严格正的常数 $4e^{-1}(1-e^{-1})$，每个单坐标影响度却满足

$$
I_i(f)\sim \frac2e\,2^{-k}
=\frac2e\,\frac{k}{n}.
$$

因为 $\log n=k\log2+\log k$，此单坐标影响度为 $(\log n)/n$ 的量级。该例子表明若只要求方差保持正的常数，不能指望每个布尔函数都有一个固定正大小的坐标影响度；下一章将由超收缩性证明这种对数量级具有普遍意义。

## 64.5 习题

<div data-mb-exercise="ch64-ex01">

证明 $I_i(f)=\sum_{S\ni i}|\widehat f(S)|^2$，再推导总影响度公式与方差上界 $\operatorname{Var}(f)\le I(f)$。

</div>

<div data-mb-exercise="ch64-ex02">

从随机翻转的条件期望推出噪声稳定性和噪声敏感性的频谱表达式，并求关于 $\rho$ 在一点的左导数。

</div>

<div data-mb-exercise="ch64-ex03">

对任意非零次数 $k$ 的字符 $\chi_S$，求其方差、总影响度与噪声敏感性，说明当 $\rho\uparrow1$ 时 $\operatorname{NS}_\rho/(1-\rho)$ 的极限。

</div>

<div data-mb-exercise="ch64-ex04">

对三坐标多数函数 $f(x)=\operatorname{sgn}(x_1+x_2+x_3)$，求 Fourier 展开、每个坐标影响度及噪声稳定性。

</div>

<div data-mb-exercise="ch64-ex05">

对 $m$ 个长度 $k$ 的 Tribes 函数，独立推导均值、方差和每一坐标影响度。取 $m=2^k$，验证方差极限及最大影响度的数量级。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
