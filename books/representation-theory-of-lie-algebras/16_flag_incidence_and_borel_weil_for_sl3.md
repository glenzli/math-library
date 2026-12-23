# 第十六章　一条入射方程怎样实现最高权模

给一个点和经过它的一条射影直线，用两个射影坐标只需写一条双线性方程。看似几何上的小限制，恰好剔除了表示论上多余的一批张量：全局截面是双齐次多项式模掉入射方程的倍数，而第七章的谐分解给出每个等价类的唯一代表。这里的一个容易踩错的地方是，第一组坐标作为函数属于自然表示的对偶；先把这个方向弄清，几何双次数与最高权的两个指标才不会写反。

## 16.1　把旗标放在两个射影平面中

取 $V=\mathbb C^3$，考虑完全旗标
$$
X=\{(\ell,M):0\subset\ell\subset M\subset V,\ \dim\ell=1,\ \dim M=2\}.
$$
将 $M$ 改记为消去它的对偶一维方向 $M^\perp\subset V^\vee$，得到 $X\subset Z=\mathbf P(V)\times\mathbf P(V^\vee)$，此处 $\mathbf P$ 参数化一维子空间。写 $X_i(v)=e_i^\vee(v)$、$Y_i(\phi)=\phi(e_i)$，则入射方程为
$$
Q(X,Y)=X_1Y_1+X_2Y_2+X_3Y_3=0.
\tag{16.1}
$$
在 $X_i\ne0$ 的图，可以从这条方程解出对偶方向的第 $i$ 个坐标；剩余两个对偶坐标不同时为零，给一条射影直线。反过来，这一解式逐个参数化满足 $\phi(v)=0$ 的旗标。两种构造在图上都由正则函数给出，故上述识别是概形的。投影到另一因子的纤维同样是射影直线。选适应旗标的基并调节其行列式为一，就能把标准旗标送到任一旗标；标准旗标的稳定子为 $G=\operatorname{SL}(V)$ 中的上三角群。

记 $\mathcal L(a,b)=\mathcal O_Z(a,b)|_X$。在旗标上，第一因子 $\mathcal L(1,0)$ 的纤维为 $\ell^\vee$；第二因子 $\mathcal L(0,1)$ 的纤维为 $(M^\perp)^\vee$，由评价同构为 $V/M$。这也是区分两个指标最直接的办法。$G$ 在多项式上用逆元作代入：$(g\cdot f)(v,\phi)=f(g^{-1}v,\phi g)$。因此 $X_i$ 张成 $V^\vee$，$Y_i$ 张成 $V$，两者的配对 $Q$ 不变。

## 16.2　用仿射图读出不用补的高次截面

以下先算射影平面的线丛上同调。标准的三个仿射图 $u_i\ne0$ 的任意交集仍仿射，故用这份覆盖的 Čech 复形。对一个 Laurent 单项式 $u^\gamma$，$\gamma_1+\gamma_2+\gamma_3=d$，令 $T=\{i:\gamma_i<0\}$。它出现在某个交集的坐标里，恰当被倒置的坐标指标集合 $J$ 包含 $T$。于是可以按单项式将整个复形拆开。

若 $T$ 是非空真子集，取 $j_0\notin T$。在含 $j_0$ 的基项上删去 $j_0$，符号取它在有序 $J$ 中的位置符号；在不含 $j_0$ 的项上取零。因为总有 $T\subset J$，删去后所得指标集仍非空。微分中添回 $j_0$ 的项给恒等，其余项前后错一个位置，符号相消，故这一块无同调。若 $T$ 为空，这就是整个二单形的上链复形，只给零次的一个副本；也可先加空集作增广再用同样的收缩。若 $T$ 是全集，则只有最高 Čech 次出现一个副本。因此
$$
H^0(\mathbf P^2,\mathcal O(d))=\mathbb C[u_1,u_2,u_3]_d,\qquad
H^1(\mathbf P^2,\mathcal O(d))=0,
\tag{16.2}
$$
而 $H^2$ 的基是所有三个指数均负、总和为 $d$ 的 Laurent 单项式的类。负次数的普通齐次多项式空间取零。特别 $d\ge-2$ 时所有正次都为零。一般的射影空间 Čech 计算可对照 [Stacks Project，Cohomology of projective space](https://stacks.math.columbia.edu/tag/01XS)。

在 $Z$ 上，分别沿两个因子的仿射覆盖取 Čech 复形，联合交集是仿射直积；对 $\mathcal O_Z(a,b)$ 取截面后得到两个复形的张量总复形。两个方向的增广在层的茎上各自可缩，所以双复形仍给解析。复数域上的向量空间复形可将边界、同调代表与通往边界的补空间分开，故总复形同调是两个因子同调的分次张量积。特别当 $a,b\ge-1$ 时，$Z$ 上没有正次同调，零次就是双齐次多项式（若有负指标则为零）。

## 16.3　截面就是第七章谐张量的几何版本

**定理 16.1（非负双次数的旗标截面）。** 若 $a,b\ge0$，则
$$
H^j(X,\mathcal L(a,b))=
\begin{cases}
H_{b,a},&j=0,\\
0,&j>0,
\end{cases}
\tag{16.3}
$$
其中 $H_{b,a}$ 是[第七章](07_sl3_harmonic_tensors_and_weight_multiplicities.md)的谐张量模，最高权为 $(b,a)$。全局截面的维数为 $(a+1)(b+1)(a+b+2)/2$。

**证明。** $X$ 由乘 $Q$ 切出，在每张仿射图上它是非零因子，所以有短正合列
$$
0\longrightarrow\mathcal O_Z(a-1,b-1)
\xrightarrow{\ \times Q\ }\mathcal O_Z(a,b)
\longrightarrow i_*\mathcal L(a,b)\longrightarrow0
\tag{16.4}
$$
（$i:X\hookrightarrow Z$）。对闭嵌入推前可以计算原子概形的上同调，例如在两边沿仿射覆盖取截面时，交于 $X$ 的图仍是仿射。两种乘积射影线丛的双次数都至少为 $-1$，由上节它们没有正次同调。长正合列因此给出正次消失，并将零次识别为
$$
\bigl(\operatorname{Sym}^a V^\vee\otimes\operatorname{Sym}^b V\bigr)
\Big/
Q\bigl(\operatorname{Sym}^{a-1}V^\vee\otimes\operatorname{Sym}^{b-1}V\bigr).
\tag{16.5}
$$
$Q$ 不变，故是表示的商。把第七章的自然生成元 $x_i$ 认作 $Y_i$、对偶生成元 $y_i$ 认作 $X_i$，(16.5) 就是 $P_{b,a}/QP_{b-1,a-1}$。谐分解的首项给出同构到 $H_{b,a}$，其不可约性、最高权与维数均由定理 7.3 给出。最高权线还可直接取截面 $Y_1^b X_3^a$：分别是自然与对偶模的最高方向，单项式不含可收缩的一对指标。$\square$

例如 $\mathcal L(1,1)$ 的所有截面来自 $V^\vee\otimes V$，其中 $Q$ 对应恒等算子。因而所得八维模是 $\mathfrak{sl}_3$ 的伴随表示。坐标的几何解释可参见 [Michel Brion，旗标簇几何讲义](https://arxiv.org/abs/math/0410240)；本章结论只用入射方程和已有谐分解，不预设一般的 Borel–Weil 定理。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 写出 $\mathcal L(1,0)$ 和 $\mathcal L(0,1)$ 的全局截面模及其最高权。直接计算 $E_{12}$ 在一次坐标上的作用，说明它为何不允许把两个模调换。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在 $X_1\ne0$、$Y_3\ne0$ 的旗标图中，把两个坐标归一为一。写出三条自由坐标；用一组取值证明截面 $X_3Y_1$ 不被入射方程杀掉。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 将 $\mathcal L(1,1)$ 的截面显式识别为迹零矩阵，写出 $G$ 的作用与李代数作用。为什么单独把任意一个 $X_iY_i$ 设成零不能正确实现这个商？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 对 $\mathcal L(2,1)$，算出最高权和维数。再把全局截面 $X_1^2Y_1$ 写成它的唯一谐代表，用 $D=\sum_i\partial_{X_i}\partial_{Y_i}$ 直接核对。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 求 $H^2(\mathbf P^2,\mathcal O(-4))$ 的 Laurent 基。用普通乘法将它与 $H^0(\mathbf P^2,\mathcal O(1))$ 配对到 $H^2(\mathbf P^2,\mathcal O(-3))$，并写出配对矩阵。

</div>
