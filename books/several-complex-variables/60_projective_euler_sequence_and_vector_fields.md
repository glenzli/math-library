# 第六十章　射影空间的 Euler 正合列与全局向量场

在齐次坐标中沿向量 $V$ 移动 $Z$，不一定真的在射影空间里走了一步：如果 $V$ 平行于 $Z$，只是换了代表。同样，同一个射影切向量在选了不同的 $Z$ 以后，对应的 $V$ 也应当一起缩放。Euler 正合列同时记下这两个事实。用它还能回答一个全局问题：射影空间上任意全纯向量场，是否真的都来自作用在齐次向量上的一个常矩阵？

## 60.1　先丢掉径向变化，再把缩放记在丛里

固定 $n\ge1$，令 $W=\mathbb C^{n+1}$，射影点 $p=[Z]$ 对应直线 $\ell=\mathbb C Z$。用 $L=\mathcal O(-1)$ 表示重言线丛，其在 $p$ 的纤维就是 $\ell$；令 $Q=(\mathbb P^n\times W)/L$ 为商丛。全纯切空间有识别
$$
                    T_p\mathbb P^n\simeq
                  \operatorname{Hom}_{\mathbb C}(\ell,W/\ell).
\tag{60.1}
$$
事实上选一个线性补空间 $W=\ell\oplus W'$。靠近 $p$ 的直线都是唯一的图像 $\{v+Bv:v\in\ell\}$，其中 $B:\ell\to W'$ 为线性映射，$B=0$ 对应 $p$。坐标的无穷小变动 $B'(0)$ 合成 $W'\to W/\ell$ 后给出 (60.1)。也可沿任意局部曲线取全纯代表 $Z(t)$：对应映射把 $Z(0)$ 送到 $Z'(0)$ 模 $\ell$。改用 $a(t)Z(t)$ 时，微分增加沿 $\ell$ 的 $a'(0)Z(0)$，而剩余项与输入恰同时乘 $a(0)$，所以映射不变。该公式在每个标准仿射图对坐标全纯，故 (60.1) 是 $T\mathbb P^n\simeq\operatorname{Hom}(L,Q)$ 的全纯丛识别。

逐纤维将一个映射 $\ell\to W$ 与 $W\to W/\ell$ 复合，得到到 $\operatorname{Hom}(\ell,W/\ell)$ 的满射，核为 $\operatorname{Hom}(\ell,\ell)$。后者由恒等映射给平凡标架，记平凡线丛为 $\mathcal O$。而 $\operatorname{Hom}(L,\mathbb P^n\times W)\simeq \mathcal O(1)\otimes W$。于是 Euler 正合列为
$$
        0\longrightarrow\mathcal O
          \longrightarrow\mathcal O(1)^{\oplus(n+1)}
          \longrightarrow T\mathbb P^n\longrightarrow0 .
\tag{60.2}
$$
在 $U_i=\{Z_i\ne0\}$ 中，若 $z_j=Z_j/Z_i$，一枚局部映射 $L\to W$ 由其在 $\sigma_i=Z/Z_i$ 上的取值 $a=(a_0,\ldots,a_n)$ 表示。相应射影切向量的坐标是 $a_j-z_j a_i$（$j\ne i$），直接来自对 $Z_j/Z_i$ 求导。核正是 $a=a_i\sigma_i$，而指定切向坐标后取 $a_i=0$ 就得到一个局部提升。这也说明 (60.2) 的正合性可逐图检查，而不是要求存在全局分裂。

## 60.2　取行列式，与前面的典范丛核对

在局部取 (60.2) 中平凡线丛的一枚标架，后接 $T\mathbb P^n$ 的局部标架提升，将它们作楔积。换提升只加平凡线方向的项，楔积后消失，因此中项行列式等于两端行列式的张量积。平凡线的行列式为 $\mathcal O$，中项的行列式为 $\mathcal O(n+1)$，所以
$$
              \det(T\mathbb P^n)\simeq\mathcal O(n+1),\qquad
                K_{\mathbb P^n}\simeq\mathcal O(-n-1).
\tag{60.3}
$$
这与[第五十一章](51_canonical_bundle_and_fubini_study_form.md)的齐次换图计算一致。此处得到的还包括切丛本身是一个商，远不只确定其行列式。

## 60.3　全局向量场的提升能否拼起来

令 $V$ 是 $\mathbb P^n$ 的全局全纯向量场。先用“取 $a_i=0$”在每张图全纯提升到 $\mathcal O(1)^{\oplus(n+1)}$。两份提升在重叠处相减落入 (60.2) 的核，因此是一份全纯函数乘平凡线的标架。三重交集上的差满足交替和为零，构成普通函数的一阶 Čech 闭链。[第五十五章](55_cech_cohomology_of_projective_line_bundles.md)给 $\check H^1(\mathcal U,\mathcal O)=0$（$n=1$ 时由顶阶公式取 $k=0$），所以可从各提升减去局部函数乘核标架，把它们拼成一个全局提升。

根据[第五十章](50_projective_space_and_homogeneous_line_bundles.md)，这个全局提升的 $n+1$ 个分量都是一次齐次式，合起来恰为 $Z\mapsto A Z$，其中 $A$ 为常复矩阵。对应的 $V$ 可写成
$$
                     V_A([Z])=\left.\frac{d}{dt}[e^{t A}Z]\right|_{t=0}.
\tag{60.4}
$$
反之任意 $A$ 都定义全局全纯向量场，矩阵指数对于所有 $t$ 可逆，不会将某个非零代表变成零。两矩阵给同一场，当且仅当它们的提升相差全局核截面；该核比照第五十章只有全局常数，送入中项即标量矩阵。因此
$$
        H^0(\mathbb P^n,T\mathbb P^n)
                  \simeq \operatorname{Mat}_{n+1}(\mathbb C)/\mathbb C\,\mathrm{Id}
\tag{60.5}
$$
作为复向量空间，其维数为 $(n+1)^2-1$。例如，在射影直线上 $A$ 的四个条目只留下一个二次多项式的三个系数，而标量矩阵给零速度。

## 习题

<div data-mb-exercise="ch60-ex01">

**练习 60.1。** 在 $Z_0=1$ 图用 $z_j=Z_j/Z_0$ 验证 (60.2) 的两箭头可写为 $b\mapsto(b,bz_1,\ldots,bz_n)$ 与 $a\mapsto(a_j-z_j a_0)_{j=1}^n$。直接证明此列在该图上正合。

</div>

<div data-mb-exercise="ch60-ex02">

**练习 60.2。** 在 $\mathbb P^1$ 的有限坐标 $z$ 中，全纯向量场写成 $p(z)\partial_z$。不用 Euler 列，证明它延拓到整条射影直线当且仅当 $p$ 是次数不超过二的多项式。给定 $p(z)=a_0+a_1z+a_2z^2$，找一个产生它的矩阵 $A$。

</div>

<div data-mb-exercise="ch60-ex03">

**练习 60.3。** 对 $A=\operatorname{diag}(\lambda_0,\ldots,\lambda_n)$ 且各 $\lambda_i$ 两两不同，找出 $V_A$ 的所有零点，并求每个零点处在仿射坐标中的一阶线性化，说明它为何可逆。

</div>

<div data-mb-exercise="ch60-ex04">

**练习 60.4。** 令 $1\le m<n$，将 $\mathbb P^m$ 用前 $m+1$ 个齐次坐标嵌入 $\mathbb P^n$。用 $W=\mathbb C^{m+1}\oplus\mathbb C^{n-m}$ 和 (60.1)，证明 $T\mathbb P^n|_{\mathbb P^m}\simeq T\mathbb P^m\oplus\mathcal O(1)^{\oplus(n-m)}$，并读出嵌入的法丛。

</div>

<div data-mb-exercise="ch60-ex05">

**练习 60.5。** 设 $n\ge2,d\ge3$，$X$ 是 $F=\sum_i Z_i^d$ 定义的 Fermat 超曲面。证明 $V_A$ 若在 $X$ 每一点都切于 $X$，则 $A$ 是标量矩阵，因而这个环境向量场为零。不必判定并不来自环境的 $X$ 上向量场。

</div>

[本章习题解答](SOLUTIONS.md#第六十章)
