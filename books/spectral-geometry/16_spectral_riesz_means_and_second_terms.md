# 第十六章　给谱计数做一次平均，能保留多少信息

计数函数在每个特征值处跳动，一个不到一个单位的阈值平移，都可能把一整份重数放进或拿出计数。可以不把阈值以下的模态一律加一，而让每个模态按离阈值多远来贡献：接近阈值的项轻一些，较早进入的项重一些。这个幂权平均能显式平滑跳跃，并保留与原计数相同的主阶信息。本章求这类平均的常数，并举例说明，热迹虽有第二项，未经平均的计数却可能根本没有常数第二项。

## 16.1　一份按离阈值距离加权的谱表

沿用第十五章的 $\mu,N,Z$。给定 $\sigma>0$，定义 Riesz 平均
$$
\mathcal R_\sigma(R)=\int_{[0,R]}(R-\lambda)^\sigma\,d\mu(\lambda).
$$
对离散谱，每个特征值的贡献是重数乘 $(R-\lambda)_+^\sigma$，恰在阈值上的项贡献零。

**定理 16.1。** 若 $\alpha>0,C>0$，则
$$
N(R)\sim CR^\alpha
\quad\Longleftrightarrow\quad
\mathcal R_\sigma(R)\sim
C\frac{\Gamma(\alpha+1)\Gamma(\sigma+1)}{\Gamma(\alpha+\sigma+1)}R^{\alpha+\sigma}.
$$

**证明。** 用 $(R-\lambda)^\sigma=\sigma\int_\lambda^R(R-s)^{\sigma-1}\,ds$ 和 Tonelli 公式，
$$
\mathcal R_\sigma(R)=\sigma\int_0^R(R-s)^{\sigma-1}N(s)\,ds.
$$
若 $N(R)\sim C R^\alpha$，换元 $s=Ru$ 后，除以 $R^{\alpha+\sigma}$ 并用支配收敛，极限为 $C\sigma\int_0^1(1-u)^{\sigma-1}u^\alpha\,du$。当 $\sigma<1$ 时在 $u=1$ 的幂奇点仍可积；$R^{-\alpha}N(Ru)\le K(1+u^\alpha)$ 对 $R\ge1$ 成立。把两个 Gamma 积分的乘积换元为「两变量之和」与「第一个变量所占比例」，得到 Beta 积分值 $\Gamma(\alpha+1)\Gamma(\sigma)/\Gamma(\alpha+\sigma+1)$，乘回 $\sigma$ 即得常数。

反过来，先对 $R$ 作 Laplace 变换。对固定 $\lambda$，令 $v=R-\lambda$，Tonelli 给
$$
\int_0^\infty e^{-tR}\mathcal R_\sigma(R)\,dR
=\Gamma(\sigma+1)t^{-\sigma-1}Z(t).
$$
若 $\mathcal R_\sigma(R)\sim D R^{\alpha+\sigma}$，换元 $R=x/t$ 并用支配收敛（由局部有限性与渐近式得 $\mathcal R_\sigma(R)\le K(1+R^{\alpha+\sigma})$），上式左边主项为 $D\Gamma(\alpha+\sigma+1)t^{-\alpha-\sigma-1}$。由热迹反推计数的定理 15.1，$N(R)$ 的主项系数于是为 $D\Gamma(\alpha+\sigma+1)/(\Gamma(\sigma+1)\Gamma(\alpha+1))$。$\square$

## 16.2　什么时候可以传送第二项

**命题 16.2。** 若已知 $N(R)=C R^\alpha+B R^\beta+o(R^\beta)$，其中 $0\le\beta<\alpha$，则
$$
\mathcal R_\sigma(R)
=C K(\alpha,\sigma)R^{\alpha+\sigma}
+B K(\beta,\sigma)R^{\beta+\sigma}
+o(R^{\beta+\sigma}),
\qquad
K(b,\sigma)=\frac{\Gamma(b+1)\Gamma(\sigma+1)}{\Gamma(b+\sigma+1)}.
$$
若计数的最后一项只知是 $O(R^\beta)$，则对应的平均余项是 $O(R^{\beta+\sigma})$。

**证明。** 两个幂项代入定理 16.1 的积分式，都精确给相应的 Beta 积分。对余项 $r(s)=o(s^\beta)$，任给 $\epsilon>0$，选 $S>0$ 使 $s\ge S$ 时 $|r(s)|\le\epsilon s^\beta$。从 $S$ 到 $R$ 的积分绝对值因而至多 $\epsilon K(\beta,\sigma)R^{\beta+\sigma}$。从零到 $S$ 的余项有界，且当 $R>2S$，权重 $(R-s)^{\sigma-1}$ 在这段为 $O(R^{\sigma-1})$，比 $R^{\beta+\sigma}$ 低至少一阶。先令 $R\to\infty$ 再令 $\epsilon\to0$ 即得。只知大 $O$ 时，同样的分割只需固定误差常数。$\square$

**例 16.3。** 谱为 $1,2,3,\ldots$ 时，
$$
Z(t)=\frac1{e^t-1}=\frac1t-\frac12+O(t),\qquad
N(R)=\lfloor R\rfloor .
$$
热迹有常数项 $-1/2$，但 $N(R)-R$ 在整数点为零，在半整数点为 $-1/2$，并无极限。若改看一阶 Riesz 平均，直接求和得
$$
\mathcal R_1(R)=\tfrac12R^2-\tfrac12R+\tfrac12\{R\}(1-\{R\}),
$$
其中 $\{R\}=R-\lfloor R\rfloor$。平均后振荡退到有界余项，才出现稳定的线性系数。这个例子否定的是一般的逐项逆推，不是否定某些几何系统在额外假设下可能有精细第二项。

## 16.3　习题

<div data-mb-exercise="ch16-ex01">

**1.** 直接对整数谱求和得到例 16.3 的 $\mathcal R_1(R)$ 精确式。检查整数阈值处是否要对重数一的谱点作特殊处理。

</div>

<div data-mb-exercise="ch16-ex02">

**2.** 对平方数谱 $\lambda_k=k^2$、$k\ge1$，计算 $\mathcal R_2(R)$ 的主项。再将其改写成 Riemann 和核对系数。

</div>

<div data-mb-exercise="ch16-ex03">

**3.** 将整数谱平移为 $\lambda_k=k+b$，其中 $k\ge1,0\le b<1$。求热迹常数项和一阶 Riesz 平均的线性项；解释为何计数仍没有稳定的常数项。

</div>

<div data-mb-exercise="ch16-ex04">

**4.** 任一系统多加入有限个固定谱点 $a_1,\ldots,a_m\ge0$，可有重复。给出 $\mathcal R_\sigma(R)$ 增量的前两个幂项，说明在 $\alpha>0$ 的定理中它为何不改变主项。

</div>

<div data-mb-exercise="ch16-ex05">

**5.** 合并两套谱 $\sqrt k$ 和 $k/3$（均取 $k\ge1$ 且计重数），求计数的两个主阶以及 $\mathcal R_1(R)$ 的两项渐近，注明余项大小。

</div>

[查看本章题解](SOLUTIONS.md#第十六章)
