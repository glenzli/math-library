# 第一百二十九章 加权 Bernoulli 噪声的紧预解、热迹与精确乘积准则

上一章的无限公平 Bernoulli 乘积给出一种满足对数 Sobolev 却预解非紧的噪声模型：无限多坐标具有同一个衰减速率。如果让不同坐标具有不同速率，就可以精确分离谱的离散性、热迹有限性和短时平滑性。本章由 Walsh 基与有限维核直接计算相应判据。

## 129.1 加权生成元及其谱

沿用 $X=\{-1,1\}^{\mathbb N}$ 和独立公平符号的乘积概率 $\mu$。对有限集 $S\subset\mathbb N$，$w_S(x)=\prod_{i\in S}x_i$ 构成 $L^2(\mu)$ 的标准正交基。给定每坐标正速率 $a_i>0$，定义加权噪声：在时间 $t\ge0$，每个坐标乘独立符号 $\varepsilon_i$，满足 $\mathbb E\varepsilon_i=e^{-t a_i}$。

对柱函数，按概率平均定义的算子 $P_t$ 正且保常数，由乘积概率的不变性得 $L^p$ 压缩。其 Walsh 乘子为

$$
P_t w_S=e^{-t\lambda_S}w_S,\qquad
\lambda_S=\sum_{i\in S}a_i,\quad\lambda_\varnothing=0 .
$$

这给 $L^2$ 上的自伴强连续半群：半群关系在每个基向量上成立，再以稠密性和压缩推广；强连续由有限基组合收敛和统一范数界得到。非负生成元 $A$ 的谱表示为

$$
Aw_S=\lambda_Sw_S,\qquad
D(A)=\left\{f:\sum_S\lambda_S^2|\widehat f(S)|^2<\infty\right\}.
$$

令 $D_i$ 为上一章的翻转半差分；由 Parseval，能量为

$$
\mathcal E(f)=\sum_S\lambda_S|\widehat f(S)|^2
=\sum_{i\ge1} a_i\|D_if\|_2^2 .
$$

所以正规截断性质仍成立。若 $a_*=\inf_i a_i>0$，由上一章非加权 LSI 与加权能量至少为 $a_*$ 倍原能量，

$$
\operatorname{Ent}_\mu(f^2)\le\frac4{a_*}\mathcal E(f).
$$

这里形式域包含于非加权形式域，因能量比较成立，因此可直接应用前章结论。谱隙则恰为 $\inf_i a_i$（允许零）：所有非空集的 $\lambda_S\ge a_*$，测试单坐标的 Rayleigh 商为 $a_i$，取下确界即得到最佳值。

## 129.2 紧预解的充要条件

对 $R\ge0$，谱子空间阶数不超过 $R$ 的维数为

$$
N_A(R)=\#\{S\subset\mathbb N: S\text{ 有限},\ \lambda_S\le R\},
$$

允许无穷。首先若 $a_i\to\infty$（等价于任给有限 $R$，满足 $a_i\le R$ 的索引仅有限多个），任何 $\lambda_S\le R$ 的集合仅能由这些有限多个索引组成；所以 $N_A(R)<\infty$。因此 $(I+A)^{-1}$ 可由保留 $\lambda_S\le R$ 的有限秩算子逼近，剩余尾部算子范数至多 $(1+R)^{-1}$，故预解紧。

反向若 $a_i$ 不趋于无穷，则存在 $R<\infty$ 及无限不同索引 $i_k$ 有 $a_{i_k}\le R$。它们的单坐标 Walsh 函数两两标准正交，而预解在这些向量上的像为 $(1+a_{i_k})^{-1}w_{\{i_k\}}$。每个像范数至少 $(1+R)^{-1}$，任意两像正交，所以不能有收敛子列。预解不紧。

由此得到准确判据

$$
\boxed{(I+A)^{-1}\text{ 紧}\quad\Longleftrightarrow\quad a_i\longrightarrow\infty.}
$$

同样，对固定 $t>0$，$P_t$ 紧也等价于这一条件：若成立，用谱截断的尾范数 $e^{-tR}$ 逼近；若不成立，则无限正交单坐标像范数至少 $e^{-tR}$。注意紧性只依据速率最终趋于无穷，并不估计它趋于无穷的速度。

## 129.3 热迹与指数求和

因为 $P_t$ 为正自伴且 Walsh 基完备，允许无穷的迹为

$$
Z(t)=\operatorname{Tr}(P_t)=\sum_{S\text{ 有限}}e^{-t\lambda_S}.
$$

先只对前 $n$ 个坐标的有限子集求和，于是

$$
Z_n(t)=\sum_{S\subset\{1,\ldots,n\}}\prod_{i\in S}e^{-ta_i}
=\prod_{i=1}^n(1+e^{-ta_i}).
$$

随 $n$ 增大所有有限子集都出现，非负求和单调趋于全迹。因此

$$
\boxed{Z(t)=\prod_{i\ge1}(1+e^{-ta_i}) .}
$$

对 $0\le x\le1$，有 $x/2\le\log(1+x)\le x$（例如积分 $1/(1+x)$ 得），故

$$
Z(t)<\infty\quad\Longleftrightarrow\quad\sum_{i\ge1}e^{-ta_i}<\infty.
$$

迹有限比紧性更强：若指数和收敛则每个项趋零，必有 $a_i\to\infty$；但若 $a_i$ 很慢地趋于无穷，指数和可能发散。

## 129.4 从有限维核到精确超收缩准则

对只涉及前 $n$ 个坐标的输入，转移密度相对于公平积概率为

$$
p_t^{(n)}(x,y)=\prod_{i=1}^n(1+e^{-ta_i}x_i y_i).
$$

由上一章的二点概率计算，最大密度恰为 $Z_n(t)$，在 $x=y$ 取得。所以有限维 $L^1\to L^\infty$ 算子范数正好为 $Z_n(t)$。在无限维中，对柱集 $\{x_1=\cdots=x_n=1\}$ 的指标乘 $2^n$，其 $L^1$ 范数一，噪声输出在同一柱集上等于 $Z_n(t)$，这个集合有正测度。因此无限维范数 $B(t)=\|P_t\|_{1\to\infty}$ 至少为每个 $Z_n(t)$。

若 $Z(t)=+\infty$，直接得到 $B(t)=+\infty$。若 $Z(t)<\infty$，则对所有有限坐标函数有 $\|P_t f\|_\infty\le Z(t)\|f\|_1$（不是必须使用包含最多坐标的柱空间，只需取任何足够大的前缀）。这些函数在 $L^1(\mu)$ 稠密。该界使输出在 $L^\infty$ 中连续延拓至全 $L^1$，而 $L^1$ 的 Markov 压缩延拓与之相同，因为概率空间上 $L^\infty$ 收敛蕴涵 $L^1$ 收敛。故无限维上界也为 $Z(t)$。与下界合并：

$$
\boxed{B(t)=Z(t)=\prod_{i\ge1}(1+e^{-ta_i})}
$$

允许取无穷。所以在这一特殊模型中，有限正时间的 $L^1\to L^\infty$ 平滑恰与该时间的有限热迹等价；不能把这一等价推广到任意 Markov 半群（第126章的 Gaussian 例子已经排除了那样的推广）。所有正时间超收缩当且仅当每个 $t>0$ 的指数和都收敛。

## 129.5 三种速率及分离例子

取正参数 $\gamma>0$。

- 若 $a_i=i^\gamma$，$t>0$ 时 $e^{-t i^\gamma}$ 的级数收敛，例如用单调函数的积分比较及换元 $u=t x^\gamma$；所以预解紧、所有正时间超收缩。
- 若 $a_i=\log(i+1)$，则 $a_i\to\infty$、预解紧；但指数和为 $\sum_{i\ge1}(i+1)^{-t}$，恰在 $t>1$ 收敛。因此晚于阈值一的时间有平滑，而所有小正时间都没有。
- 若 $a_i=\log\log(i+e^e)$，则仍有 $a_i\to\infty$，但正时间指数和为 $\sum_i(\log(i+e^e))^{-t}$，对每个固定 $t>0$ 均发散。理由是对于充分大 $i$ 有 $(\log(i+e^e))^t\le i^{1/2}$，于是项至少 $i^{-1/2}$。因此预解紧，却没有任何有限正时间的此类平滑。

这三种序列均有 $a_*>0$，故同时满足前面给出的 LSI 和所有正参数超 Poincaré。对照第128章的等速模型 $a_i=1$（其预解不紧），可见 LSI、超 Poincaré、紧预解、某正时间迹有限与所有正时间超收缩之间存在不同层次。下一章将对第一个幂增长例子进一步求短时热迹及大能量谱计数的精确对数渐近。

## 习题

<div data-mb-exercise="ch129-ex01">

证明加权噪声的 Walsh 乘子、能量与谱隙，并在 $a_*>0$ 时导出维数无关 LSI 上界。

</div>

<div data-mb-exercise="ch129-ex02">

证明紧预解和固定正时间热算子紧性都等价于 $a_i\to\infty$，明确不成立时的正交序列反例。

</div>

<div data-mb-exercise="ch129-ex03">

证明热迹乘积公式，并证明有限性等价于 $\sum_i e^{-ta_i}<\infty$。

</div>

<div data-mb-exercise="ch129-ex04">

从有限维转移密度推导无限维的准确 $L^1\to L^\infty$ 范数，解释有限乘积界怎样推广到所有 $L^1$ 函数。

</div>

<div data-mb-exercise="ch129-ex05">

对三个示例速率逐一判断紧预解、热迹有限的时间范围和超收缩，说明 LSI 并不能区分这些情形。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
