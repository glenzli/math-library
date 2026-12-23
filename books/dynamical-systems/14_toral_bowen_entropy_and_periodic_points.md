# 第十四章　沿轨道看 n 步，能区分多少条初始位置

上一章从 Fourier 波看出双曲环面的混合，这一章换成一个更直接的观测：在每一步都以同样的空间分辨率看点的位置，能区分多少份不同的轨道记录？局部有一个方向越来越难隐藏，初始误差只要稍大，经过几步就会被拉到分辨率之外。另一个方向则会缩短，初始误差可以大一些。把这一薄一厚的两个尺度分别算清，就能直接计出拓扑熵；周期点的另一条格点计数也将给出同一个指数。

## 14.1 一串很小的周期位移，何时可以真当成线性位移

沿用[第十三章](13_hyperbolic_torus_and_fourier_mixing.md)的 $T(x)=Ax$ 与 $\Lambda=|\lambda_u|>1$。环面平坦距离定义为 $d(x,y)=\min_{m\in\mathbb Z^2}|x-y-m|$（用任意代表点）。看 $n$ 步的轨道距离定义为
$$
d_n(x,y)=\max_{0\le j<n}d(T^j x,T^j y).
$$
记 $B_n(x,\epsilon)=\{y:d_n(x,y)<\epsilon\}$，称为 Bowen 球。它通常不是普通的圆球。

**命题 14.1（小 Bowen 球的面积）。** 对只依赖 $A$ 的充分小的 $\epsilon>0$，存在常数 $c_A,C_A>0$，使对所有 $n\ge1$ 与 $x$，
$$
c_A\epsilon^2\Lambda^{-(n-1)}
\le \mu(B_n(x,\epsilon))
\le C_A\epsilon^2\Lambda^{-(n-1)} .
$$

**证明。** 因 $T$ 是群同态，只需取 $x=0$。令 $0<\epsilon<1/2$ 且 $(\|A\|_{\mathrm{op}}+1)\epsilon<1$。若 $y$ 在 Bowen 球内，每个 $T^j y$ 都有唯一的范数小于 $\epsilon$ 的代表向量 $v_j$。因 $v_{j+1}-Av_j$ 是整数向量而范数小于 $1$，它只能为零。所以 $v_j=A^jv_0$，不能每一步任意再绕一圈。反过来，若某 $v$ 满足 $|A^jv|<\epsilon$ 对 $0\le j<n$ 都成立，其投影就在 Bowen 球内。集合恰是这些小向量的投影，且初始球内投影为单射、不改面积。

在 $A$ 的实际特征基写 $v=\alpha v_u+\beta v_s$，特征向量取单位长度。首时刻小，给 $|\beta|\le C\epsilon$；末时刻小，给 $|\alpha|\le C\epsilon\Lambda^{-(n-1)}$，两步均用该固定基的坐标投影有界性。反过来，若 $|\alpha|<\epsilon\Lambda^{-(n-1)}/4$ 且 $|\beta|<\epsilon/4$，则每个 $0\le j<n$ 都有 $|A^jv|\le|\alpha|\Lambda^j+|\beta|\Lambda^{-j}<\epsilon$。特征坐标变回普通面积只乘一个固定非零行列式，故上下两矩形的面积给出所列估计。

## 14.2 从分辨率数出拓扑熵

记 $s_n(\epsilon)$ 为按 $d_n$ 两两距离至少 $\epsilon$ 的点集的最大大小，沿用[第十一章](11_affine_horseshoe_and_topological_entropy.md)的轨道分离定义，拓扑熵为
$$
h_{\mathrm{top}}(T)=\lim_{\epsilon\downarrow0}\limsup_{n\to\infty}
\frac1n\log s_n(\epsilon).
$$

**定理 14.2（二维双曲环面的拓扑熵）。** $h_{\mathrm{top}}(T)=\log\Lambda$。

**证明。** 对任意两两分离的点集，半径 $\epsilon/2$ 的开 Bowen 球互不交，故点数至多为 $\mu(B_n(0,\epsilon/2))^{-1}$。而一个最大分离点集的半径 $\epsilon$ 的开 Bowen 球覆盖全环面；若某点不在覆盖中，它离所有已有点都至少 $\epsilon$，就还能添加。故最大点数至少为 $\mu(B_n(0,\epsilon))^{-1}$。最大值有限且存在，因为 $d_n$ 是在紧致环面上的连续度量，从有限个小球覆盖即可给出分离集的大小上界。用命题 14.1，前两个倒数只差常数，各自正比于 $\epsilon^{-2}\Lambda^{n-1}$；对每个充分小的固定 $\epsilon$，取 $\log$ 后除以 $n$，极限都是 $\log\Lambda$。因而再取分辨率极限也不改变结果。

## 14.3 留在原处和轨道分离的共同指数

**定理 14.3（周期点的格点计数）。** 对每个整数 $n\ge1$，
$$
|\operatorname{Fix}(T^n)|=|\det(A^n-I)|
=|(\lambda_u^n-1)(\lambda_s^n-1)|.
$$
这里计入最小周期整除 $n$ 的所有点。并且
$$
\lim_{n\to\infty}\frac1n\log|\operatorname{Fix}(T^n)|=\log\Lambda .
$$

**证明。** 令 $C=A^n-I$，双曲性保证它非奇异。环面点 $x$ 满足 $T^n x=x$ 当且仅当代表点满足 $Cx\in\mathbb Z^2$。映射 $x\mapsto Cx\bmod C\mathbb Z^2$ 给出固定点集合到 $\mathbb Z^2/C\mathbb Z^2$ 的双射：逆向可取 $C^{-1}$ 作用在整数代表点上，而改代表点只改变一个整数向量。这个格指数为 $|\det C|$，因为 $C\mathbb Z^2$ 的基本平行四边形面积为 $|\det C|$；也可用 $\mathbb Z^2/C\mathbb Z^2$ 的陪集代表各移一个单位方格，拼成同一子格的基本区域。陪集有限，例如 $C$ 的伴随矩阵给 $|\det C|\mathbb Z^2\subset C\mathbb Z^2$。因此计数成立。末式中 $|\lambda_s|<1$，所以第二个因子趋于 $1$；第一个因子除以 $\Lambda^n$ 也趋于 $1$。取对数并除以 $n$ 即得增长率。

拓扑熵是通过分离任意轨道而算出来的，周期点则通过定点方程而得到。这两个指数在本例相同，并不是先假定了「周期点的增长总等于拓扑熵」。环面自同构与熵的更深层关系可参读 [Adler 与 Weiss 的研究](https://cris.huji.ac.il/en/publications/similarity-of-automorphisms-of-the-torus/)；本章没有把拓扑熵等同于任意不变测度的测度熵。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 取 $A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$，求 $n=1,2,3,4$ 的 $|\operatorname{Fix}(T^n)|$，再分别求最小周期恰为 $n$ 的点数与轨道条数。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 改测两侧的轨道：$d_{[-n,n]}(x,y)=\max_{-n\le j\le n}d(T^j x,T^j y)$。证明小球面积与 $\epsilon^2\Lambda^{-2n}$ 同阶。若将分离集对数除以观测步数 $2n+1$，所得指数是多少？

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 对正整数 $m$，求 $h_{\mathrm{top}}(T^m)$ 和 $h_{\mathrm{top}}(T^{-1})$。说明 $T$ 和 $T^{-1}$ 的 $n$ 次固定点集合为什么完全一样。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 取反向定向的 $A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$。设 $L_n=\operatorname{tr}(A^n)$，给出 $\#\operatorname{Fix}(T^n)$ 对 $L_n$ 的表达式，算出前四个数，并求拓扑熵。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 令 $P_n$ 表示最小周期恰为 $n$ 的点数。用定理 14.3 证明 $P_n=\Lambda^n+O(\Lambda^{n/2})$，从而去掉短周期后仍有同样的增长指数。

</div>
