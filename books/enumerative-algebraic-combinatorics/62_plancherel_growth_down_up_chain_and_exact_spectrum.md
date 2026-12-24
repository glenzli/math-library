# 第六十二章　Plancherel 增长与 Young 格下上链的精确谱

在 Young 格上，每张标准杨表是一条从空图走到给定形状的向上路径。若希望随机形成一个大小为 $n$ 的划分，简单地在每步均匀选可添角通常不会得到标准表计数所决定的自然分布。利用各形状的标准表数可以定义一对概率归一的增格与删格规则，恰好在相邻秩的 Plancherel 分布之间相互逆向。进一步，在固定秩上先按删格规则下降一级，再按添格规则回到原秩，便得到一个自然可逆的有限 Markov 链。其转移矩阵与上一章前的 Young 格升降算子只差对角共轭，因此可以不做随机模拟，直接求出全部特征值、各重数及谱间隙。

## 62.1 两个相邻秩间的概率规则

记 $Y_n$ 为大小为 $n$ 的划分集合，$f^\lambda$ 为形状 $\lambda$ 的标准杨表个数。由[升降算子平方和](60_young_lattice_differential_poset_and_normal_ordering.md)，有
$$
 \sum_{\lambda\in Y_n}(f^\lambda)^2=n!,
 \qquad
 \pi_n(\lambda)=\frac{(f^\lambda)^2}{n!}
$$
是 $Y_n$ 上的概率分布，称为 Plancherel 分布。每个合法形状都有标准表（例如按行填入连续整数），故其概率严格为正。

若 $\rho\gtrdot\lambda$，定义上升一步概率
$$
 p^\uparrow_n(\lambda,\rho)=
       \frac{f^\rho}{(n+1)f^\lambda},
$$
其余位置设为零。若 $\lambda\lessdot\rho$，定义下降一步概率
$$
 p^\downarrow_{n+1}(\rho,\lambda)=
       \frac{f^\lambda}{f^\rho}.
$$
下降的归一性来自标准表按最大编号位置分类：$f^\rho=\sum_{\lambda\lessdot\rho}f^\lambda$。上升的归一性来自 $D U^{n+1}\varnothing=(n+1)U^n\varnothing$。取形状 $\lambda$ 的系数，得到
$$
 \sum_{\rho\gtrdot\lambda}f^\rho=(n+1)f^\lambda.
$$
因此两个规则的每行概率和均为一。

另外，相邻形状间有概率流恒等式
$$
 \pi_n(\lambda)p^\uparrow_n(\lambda,\rho)
 =\frac{f^\lambda f^\rho}{(n+1)!}
 =\pi_{n+1}(\rho)p^\downarrow_{n+1}(\rho,\lambda).
$$
由此对一边求和即可看出：若以 $\pi_n$ 出发做上升一步，所得分布为 $\pi_{n+1}$；若以 $\pi_{n+1}$ 出发做下降一步，则回到 $\pi_n$。从空图按上升规则逐步增长得到一个形状过程，其每个固定时刻的边缘分布都是相应秩上的 Plancherel 分布。

## 62.2 下上转移矩阵与算子共轭

固定 $n\ge1$，定义下上链 $P_n$：从 $\lambda\in Y_n$ 先降到 $\nu\in Y_{n-1}$，再升到 $\mu\in Y_n$。其转移概率为
$$
\begin{aligned}
 P_n(\lambda,\mu)
 &=\sum_{\substack{\nu\lessdot\lambda\\\nu\lessdot\mu}}
     \frac{f^\nu}{f^\lambda}\frac{f^\mu}{n f^\nu}\\
 &=\frac{f^\mu}{nf^\lambda}
        \#\{\nu:\nu\lessdot\lambda,\ \nu\lessdot\mu\}.
\end{aligned}
$$
设矩阵 $M_n$ 为 $UD$ 在秩 $n$ 的杨图正交基上的矩阵，它正好计数共下覆盖；由于 $UD$ 是自伴随算子，$M_n$ 对称。令 $\Lambda_n$ 为对角矩阵，其对角项为 $f^\lambda$。按转移矩阵的行是起点、列是终点的约定，上式写成
$$
 P_n=\frac1n\Lambda_n^{-1}M_n\Lambda_n.
$$
它显式说明下上链的谱完全由 $UD$ 决定。同时，
$$
 \pi_n(\lambda)P_n(\lambda,\mu)
 =\frac{f^\lambda f^\mu}{n\cdot n!}M_n(\lambda,\mu)
$$
对 $\lambda,\mu$ 对称，故下上链以 $\pi_n$ 为可逆平稳分布。自环也总存在，因为任何非空杨图均有可删角。不同形状间的连通性也可从谱的唯一顶特征值看出：有限可逆链若有多个互不通信的分支，特征值一的重数至少为分支数。

类似地，上下链 $\widehat P_n$ 从 $Y_n$ 先升到 $Y_{n+1}$ 再下降，其转移矩阵为
$$
 \widehat P_n=\frac1{n+1}\Lambda_n^{-1}
       (DU)|_{V_n}\Lambda_n.
$$
由 $DU=UD+1$，可得到这两个固定秩链之间的精确关系
$$
 \widehat P_n=\frac{n}{n+1}P_n+\frac1{n+1}I.
$$
也就是说上下链相当于先以概率 $1/(n+1)$ 什么都不做，其余概率执行一次下上链。

## 62.3 全部特征值与谱间隙

令 $p(k)$ 为 $k$ 的划分数，约定 $p(-1)=0$。由第60章的分解，$UD$ 在秩 $n$ 的特征值 $k$ 的重数为 $p(n-k)-p(n-k-1)$。因此 $P_n$ 的全部特征值与重数是
$$
 \theta_k=\frac kn,\qquad
 \operatorname{mult}(\theta_k)=p(n-k)-p(n-k-1),
 \qquad 0\le k\le n.
$$
零重数不应列入实际谱。同理 $\widehat P_n$ 的对应特征值为 $(k+1)/(n+1)$，重数完全相同。

顶特征值一的重数为 $p(0)-p(-1)=1$。下一个候选 $k=n-1$ 的重数为 $p(1)-p(0)=0$；若 $n\ge2$，$k=n-2$ 的重数为 $p(2)-p(1)=1$，所以非平凡最大特征值恰为 $(n-2)/n$。所有特征值非负，故下上链的谱间隙为 $2/n$，上下链为 $2/(n+1)$。秩零与一只有一个形状，链只有平稳方向，不必在这两个退化秩上使用非平凡谱间隙的公式。

例如 $n=3$ 时，划分数为三，谱是 $1,1/3,0$。它们的全部重数均为一。作为一个有限状态可逆链，这给出从任意初始分布趋近 Plancherel 分布的谱收缩信息；下一章还将从转移幂直接构造一个概率混合分解，得出不依赖初始形状的小而透明的总变差距离界。

## 习题

<div data-mb-exercise="ch62-ex01">

在秩二上，列出从形状 $(2)$ 到秩三每种可添格形状的上升概率，再列出形状 $(2,1)$ 降到秩二各形状的概率，核对两种归一性。

</div>

<div data-mb-exercise="ch62-ex02">

对秩二的两种划分写出下上链的完整转移矩阵、平稳分布及特征值，直接验证可逆性。

</div>

<div data-mb-exercise="ch62-ex03">

在秩三，将状态按 $(3),(2,1),(1,1,1)$ 排列，计算 $P_3$ 的转移矩阵，并核对 Plancherel 分布确为其平稳分布。

</div>

<div data-mb-exercise="ch62-ex04">

利用 $DU-UD=1$ 和对角共轭证明 $\widehat P_n=\frac{n}{n+1}P_n+\frac1{n+1}I$。解释为什么两个链的谱重数一致、谱间隙却不相同。

</div>

<div data-mb-exercise="ch62-ex05">

已知 $p(0)=1,p(1)=1,p(2)=2,p(3)=3,p(4)=5$。求秩四下上链的全部特征值、重数、谱间隙，并写出其上下链的对应特征值与间隙。

</div>
