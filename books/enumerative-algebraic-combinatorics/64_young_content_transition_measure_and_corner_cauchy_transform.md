# 第六十四章　杨图角格的内容转移测度：有理函数的留数就是添格概率

Plancherel 增长规则根据每个添格后形状的标准表数给出概率，直接计算时似乎要对每一种新形状重新应用钩长公式。其实这些概率只依赖于杨图边界上可添格和可删格的内容坐标，而且可以全部收进同一个有理函数：它的极点是可添格内容，它的零点是可删角内容，每个极点的留数正是对应的增长概率。这种表达将行长中的大量阶乘约去，再进一步改写为边界角之间的距离。更重要的是，展开在无穷远处可以直接得到新增格内容的条件矩，从而把增长过程的几何与概率联系起来。

## 64.1 内容坐标与标准表数的行长公式

对杨图格子 $(i,j)$（第 $i$ 行、第 $j$ 列），定义内容为 $j-i$。记可添格的内容集合为 $\mathcal A(\lambda)$，可删角格的内容集合为 $\mathcal R(\lambda)$。每个可添位置具有不同内容，因为随行号增加，合法位置的列号非增，故其内容严格递减；可删角亦然。

设 $|\lambda|=n$，在 $\lambda$ 末尾补至少一条零行，共 $\ell$ 行，记
$$
 a_i=\lambda_i+\ell-i,\qquad
 a_1>a_2>\cdots>a_\ell=0.
$$
由[标准表的行长行列式](10_standard_tableaux_and_hook_lengths.md)的计算，有
$$
 f^\lambda=n!\frac{\prod_{i<j}(a_i-a_j)}{\prod_i a_i!}.
$$
若在第 $i$ 行合法添格，得到 $\rho$，则其 $a_i$ 增加一，其余 $a_j$ 不变。代入 Plancherel 增长概率得
$$
 p_i=\frac{f^\rho}{(n+1)f^\lambda}
     =\frac1{a_i+1}\prod_{j\ne i}
          \frac{a_i+1-a_j}{a_i-a_j}.
$$
这里分子中的差无须绝对值，因为合法添格不改变下降次序。若第 $i$ 行不是可添行，则上一行与该行同长，于是 $a_{i-1}=a_i+1$，该乘积自动为零。末尾补零的各行中至多第一条零行可添格，符合杨图约定。

## 64.2 角格有理函数与添格留数

定义有理函数
$$
 G_\lambda(z)
 =\frac1{z+\ell}
       \prod_{i=1}^\ell
          \frac{z+\ell-a_i}{z+\ell-a_i-1}.
$$
每个候选极点位于 $z=a_i+1-\ell=\lambda_i+1-i$，即候选添格内容。它们彼此不同，且与 $-\ell$ 不同。由于 $a_\ell=0$，因子 $1/(z+\ell)$ 被最后一行分子约掉。若某候选添格不合法，则其分母零点同时等于上一行的分子零点，因为 $a_{i-1}=a_i+1$，故该极点消去。

剩余分子因子对应合法可删角的内容：原来第 $i$ 行的分子零点为 $a_i-\ell=\lambda_i-i$，若该行与下一行同长，则 $a_i=a_{i+1}+1$，恰被下一行的分母因子约去；末尾的全零行最终约去。因此经过所有这些消去，刚好留下
$$
 G_\lambda(z)=
 \frac{\prod_{b\in\mathcal R(\lambda)}(z-b)}
      {\prod_{c\in\mathcal A(\lambda)}(z-c)}.
$$
特别地，该式与补零行数无关。

对一个合法可添角内容 $c=a_i+1-\ell$，原乘积在 $z=c$ 的留数为
$$
 \operatorname{Res}_{z=c}G_\lambda(z)
 =\frac1{a_i+1}
    \prod_{j\ne i}\frac{a_i+1-a_j}{a_i-a_j}
 =p_i.
$$
此外 $G_\lambda(z)=O(z^{-1})$ 当 $z\to\infty$，所有极点均为简单极点，故部分分式没有多项式部分。令 $p_\lambda(c)$ 为跳到内容 $c$ 的增长概率，便得到
$$
 \boxed{\displaystyle
 G_\lambda(z)=\sum_{c\in\mathcal A(\lambda)}
                 \frac{p_\lambda(c)}{z-c}.}
$$
这是条件新增格内容的 Cauchy 变换：有限离散概率分布各点权重即相应的留数。具体地，
$$
 p_\lambda(c)=
 \frac{\prod_{b\in\mathcal R(\lambda)}(c-b)}
      {\prod_{a\in\mathcal A(\lambda),\ a\ne c}(c-a)} .
$$
空图时 $\mathcal A=\{0\}$、$\mathcal R=\varnothing$，有 $G(z)=1/z$，与第一步内容恒为零一致。

## 64.3 从边界差幂和读出低阶条件矩

记 $X_\lambda$ 为从 $\lambda$ 按 Plancherel 增长一步所添加格的随机内容。定义边界幂和差
$$
 \Delta_k=\sum_{a\in\mathcal A(\lambda)}a^k
          -\sum_{b\in\mathcal R(\lambda)}b^k \qquad(k\ge1).
$$
在无穷远处作形式展开，由有理函数边界乘积得
$$
 \log(zG_\lambda(z))=\sum_{k\ge1}\frac{\Delta_k}{kz^k}.
$$
另一方面，由概率部分分式，
$$
 zG_\lambda(z)=\sum_{d\ge0}\frac{\mathbb E[X_\lambda^d]}{z^d}.
$$
所以只要计算边界差幂和就能恢复条件矩。

利用未经消去的行长变换，
$$
 \Delta_k=(-\ell)^k+\sum_{i=1}^\ell
        [(\lambda_i+1-i)^k-(\lambda_i-i)^k].
$$
当空图时该式因望远镜相消为零。现在沿任意合法添格路径生成 $\lambda$，每次添入内容为 $c$ 的格，只有该行的一项改变，其改变正好是
$(c+1)^k-2c^k+(c-1)^k$。于是
$$
 \Delta_k=\sum_{(i,j)\in\lambda}
 \bigl[(j-i+1)^k-2(j-i)^k+(j-i-1)^k\bigr].
$$
记 $C(\lambda)$ 为全图内容之和，$Q(\lambda)$ 为内容平方和。展开前几个二阶差分得
$$
 \Delta_1=0,\quad \Delta_2=2n,\quad
 \Delta_3=6C(\lambda),\quad \Delta_4=12Q(\lambda)+2n.
$$
将对数级数还原为指数级数并逐阶比较，得到
$$
 \mathbb E[X_\lambda]=0,\qquad
 \mathbb E[X_\lambda^2]=n,\qquad
 \mathbb E[X_\lambda^3]=2C(\lambda),\qquad
 \mathbb E[X_\lambda^4]=3Q(\lambda)+\frac{n(n+1)}2.
$$
其中第四矩的额外 $n^2/2$ 来自对数级数二次项的平方。这些是给定形状后的精确条件矩，不需要取极限，也不是仅对形状平均后成立的等式。

## 习题

<div data-mb-exercise="ch64-ex01">

对形状 $(2,1)$ 列出可添、可删角格内容，写出 $G_\lambda(z)$，利用留数求每个添格概率，并核对其和为一。

</div>

<div data-mb-exercise="ch64-ex02">

取单行形状 $(n)$（$n\ge1$）。求全部可添和可删内容、Cauchy 变换及两个添格概率，并直接核对新增内容的均值为零、二阶矩为 $n$。

</div>

<div data-mb-exercise="ch64-ex03">

从 $G_\lambda$ 的原行长乘积出发，解释为什么相邻等长行会使候选添格极点被约掉，并说明末行补零如何造成 $z+\ell$ 的因子相消。

</div>

<div data-mb-exercise="ch64-ex04">

直接计算 $\lambda=(2)$ 的内容和、内容平方和，利用本章条件三、四阶矩公式求新增内容三、四阶矩，再用两个添格概率独立核对。

</div>

<div data-mb-exercise="ch64-ex05">

由二阶差分幂和公式推导 $\Delta_4=12Q(\lambda)+2n$，再用指数展开说明第四矩为何还必须多出 $n^2/2$，而不只是 $\Delta_4/4$。

</div>
