# 第八章　把切平面的面积拼成曲面的面积

一张纸平放在桌面上时，桌边的方格就能量它的面积。把纸倾斜以后，影子短了，纸本身却没变；如果把纸弯成光滑曲面，影子的每一小格还要各乘一个不同的系数。第一章用任意小盖片的直径给集合计费，第三章用 Lipschitz 映射比较长度。这一章要让这两种语言在面积上接起来：先保证一个水平单位方格的面积确实是 $1$，再从导数读出倾斜和拉伸的共同系数。最后必须说明，逐块这么计算得到的是曲面作为集合的面积，而不是一张参数表走了几遍的总面积。

## 8.1 先校准平面上的单位面积

在第一章，$\mathcal H^s$ 以 $\sum_j(\operatorname{diam}U_j)^s$ 计费，没有在前面乘常数。取正整数 $m$，用单位立方体校准这个常数。这里先补上把 Borel 集用于可列可加的依据。设 $\mu=\mathcal H^m$，对距离严格为正的两个集合 $E,F$，当覆盖尺度小于两者距离时，没有任何盖片能同时接触两者。将盖片分开并让尺度趋于零，得到 $\mu(E\cup F)=\mu(E)+\mu(F)$。

为看出开集 $O$ 满足 Carathéodory 的可测性判据，任取集合 $A$，只需讨论 $\mu(A)<\infty$ 且 $O^c\ne\varnothing$ 的情形。设 $r(x)=\operatorname{dist}(x,O^c)$，$A_i=A\cap\{r\ge 1/i\}$。$A_i$ 与 $A\setminus O$ 距离为正，故
$\mu(A)\ge\mu(A_i)+\mu(A\setminus O)$。
再将靠近边界的部分分成壳
$$
E_j=A\cap\{1/(j+1)\le r<1/j\},\qquad j=1,2,\ldots .
$$
因为距离函数是 $1$-Lipschitz，偶数壳的任意有限子族两两间距为正，奇数壳也一样。它们分别利用前面的可加性，总费用各不超过 $\mu(A)$，所以 $\sum_j\mu(E_j)<\infty$。由
$(A\cap O)\setminus A_i\subseteq\bigcup_{j\ge i} E_j$，得
$\mu(A\cap O)\le\mu(A_i)+\sum_{j\ge i}\mu(E_j)$。让 $i\to\infty$，就有 $\mu(A)\ge\mu(A\cap O)+\mu(A\setminus O)$，反向由次可加性。由 Carathéodory 定理，可测集合构成 $\sigma$ 代数而 $\mu$ 在其中可列可加。所有开集都在其中，故也包含 Borel 集。

**命题 8.1（归一化的 Hausdorff 测度）。** 设
$$
c_m=\mathcal H^m([0,1]^m)\quad\text{（在 $\mathbb R^m$ 内计算）},
\qquad
\mathscr H^m=c_m^{-1}\mathcal H^m.
\tag{8.1}
$$
则 $0<c_m<\infty$。$\mathscr H^m$ 在 $\mathbb R^m$ 的 Borel 集上等于 Lebesgue 测度 $\mathcal L^m$；在任意欧氏空间中的 $m$ 维仿射平面上，它等于平面自身通过正交坐标得到的 $m$ 维体积。

**证明。** 直径为 $d$ 的非空有界盖片可装入各边长不超过 $d$ 的坐标盒，所以覆盖单位立方体的盖片都有 $\sum_j(\operatorname{diam}U_j)^m\ge1$，由 Lebesgue 外测度的次可加性得 $c_m\ge1$。反过来，用边长 $1/N$ 的 $N^m$ 个小立方体覆盖，费用为 $m^{m/2}$，而直径随 $N$ 趋于零，故 $c_m\le m^{m/2}$。

平移不改 Hausdorff 测度，整体伸缩 $r>0$ 使 $m$ 次测度乘以 $r^m$；两个结论都可通过来回变换覆盖直接得到。单位立方体的边界也有 $\mathcal H^m$ 测度零：每张面可用 $O(N^{m-1})$ 个直径 $O(N^{-1})$ 的盖片覆盖，总费用趋于零；$m=1$ 时边界只是两点。因此任一半开二进立方体的 $\mathscr H^m$ 测度恰是其边长的 $m$ 次方，与 $\mathcal L^m$ 相同。这些立方体生成 Borel $\sigma$ 代数，并且用可数个有限测度的立方体覆盖 $\mathbb R^m$；由测度唯一性，两者在所有 Borel 集上相等。最后，对平面内的集合，允许使用环境空间的盖片不改变费用：把每块盖片与平面相交，直径不会增大。从 $\mathbb R^m$ 保距地搬到平面也不改费用，故结论成立。

第三章已经证明过 Lipschitz 映射的覆盖费用估计。乘上同一个归一化常数后，对 $L$-Lipschitz 映射 $F$，仍有 $\mathscr H^m(F(E))\le L^m\mathscr H^m(E)$。这在后面的曲面比较里将来回使用两次。$m=1$ 时，第一章直接算得 $c_1=1$，所以本章记号和第三章的长度数值一致。

## 8.2 一个线性映射怎样改变 $m$ 维体积？

**定义 8.2（$m$ 维 Jacobian）。** 对 $m\le n$ 和线性映射 $A:\mathbb R^m\to\mathbb R^n$，定义
$$
J_m A=\sqrt{\det(A^{\mathsf T}A)} .
$$
$A^{\mathsf T}A$ 是列向量的 Gram 矩阵；定义中的量是一个非负的体积倍率，而非带有方向符号的行列式。

**命题 8.3（斜平面上的线性面积）。** 若 $A$ 满列秩，则对每个 Borel 集 $E\subset\mathbb R^m$，
$$
\mathscr H^m(AE)=J_m A\,\mathcal L^m(E).
\tag{8.2}
$$
若 $A$ 秩小于 $m$，则 $\mathscr H^m(AE)=0$；此时不必把零乘以可能无穷的 $\mathcal L^m(E)$。

**证明。** 满秩时，给 $A(\mathbb R^m)$ 选一个正交坐标同构 $Q:\mathbb R^m\to A(\mathbb R^m)$，写 $A=QB$。$Q$ 保距、$B$ 是可逆的 $m\times m$ 矩阵，且 $A^{\mathsf T}A=B^{\mathsf T}B$，故 $J_m A=|\det B|$。命题 8.1 与 Lebesgue 测度的线性换元给出（8.2）。若秩为 $r<m$，像包含于一个 $r$ 维线性平面。在该平面的任一有界盒上，$O(N^r)$ 个直径 $O(N^{-1})$ 的小盖片已足够，因而原始 $m$ 次费用随 $N$ 增大趋于零。用可数个这样的有界盒耗尽平面，结论随可列次可加性成立。

## 8.3 从切平面估计到真正的面积公式

**定理 8.4（光滑单射的面积公式）。** 设 $U\subseteq\mathbb R^m$ 是开集，$1\le m\le n$，$F:U\to\mathbb R^n$ 为 $C^1$ 单射，且每个点的 $DF(x)$ 都满列秩。则对每个 Borel 集 $E\subseteq U$，$F(E)$ 是 Borel 集，并且
$$
\mathscr H^m(F(E))=\int_E J_m DF(x)\,d\mathcal L^m(x).
\tag{8.3}
$$
若 $w:F(E)\to[0,\infty]$ 为 Borel 函数，还可以带权积分：
$$
\int_{F(E)} w\,d\mathscr H^m
=\int_E w(F(x))J_m DF(x)\,d\mathcal L^m(x).
\tag{8.4}
$$

**证明。** 先取一个闭立方体 $Q\subset U$，令 $E\subset Q$。$F$ 在 $Q$ 上的限制是紧空间到 Hausdorff 空间的连续单射，故是到其闭像的同胚。因此每个这样的 $F(E)$ 都是 Borel 集。由满秩及紧致性，
$$
s_Q=\min_{\substack{x\in Q\\ |v|=1}}|DF(x)v|>0.
$$
将 $Q$ 划分为直径至多 $\delta$ 的不交 Borel 小块 $Q_j$，每块是小闭立方体去掉某些重复公共面所得，选取小闭立方体内一点 $x_j$，记 $A_j=DF(x_j)$。对同块内 $x,y$，连接它们的线段留在相应的闭立方体。由积分形式的中值公式和 $DF$ 在 $Q$ 上的一致连续性，
$$
|F(x)-F(y)-A_j(x-y)|
\le \omega_Q(\delta)|x-y|
\le \frac{\omega_Q(\delta)}{s_Q}|A_j(x-y)| ,
$$
其中 $\omega_Q(\delta)$ 为 $DF$ 在距离不超过 $\delta$ 的两点上的最大算子范数差，且趋于零。记 $\varepsilon_\delta=\omega_Q(\delta)/s_Q<1$（细网格时可保证）。因此，$A_j(x)$ 到 $F(x)$ 的对应在该块上把距离缩放在 $1-\varepsilon_\delta$ 和 $1+\varepsilon_\delta$ 之间。对这个映射及其逆分别用 Lipschitz 覆盖估计，并用（8.2）计算线性像，得到
$$
(1-\varepsilon_\delta)^m J_m A_j\,\mathcal L^m(E\cap Q_j)
\ \le\ \mathscr H^m(F(E\cap Q_j))
\ \le\ (1+\varepsilon_\delta)^m J_m A_j\,\mathcal L^m(E\cap Q_j).
$$
由于 $F$ 单射，各块的像不交，可以相加。$J_m DF$ 在 $Q$ 上一致连续，故中间使用的标签和 $\sum_j J_m A_j\,\mathcal L^m(E\cap Q_j)$ 收敛到 $\int_E J_m DF$：标签值与原被积函数之差的一致上界趋于零，乘以有限的 $\mathcal L^m(Q)$ 即得。这不要求 $E$ 本身有规则边界。夹逼便得到（8.3）。

一般的 $U$ 可用可数个闭立方体 $Q_j\subset U$ 覆盖。依次去掉已经覆盖过的部分，将 $E$ 分成不交 Borel 集，每一块包含在某个闭立方体中。它们的像为 Borel 且不交；用可列可加性得到全局的（8.3）和 Borel 性。对 $F(E)$ 的 Borel 子集的指示函数，式（8.4）就是（8.3）用于相应的 Borel 原像；推广到非负简单函数并单调取极限，即得带权公式。

**推论 8.5（图像面积及整流性）。** 对 $C^1$ 映射 $u:U\subseteq\mathbb R^m\to\mathbb R^k$，其图参数 $\Gamma_u(x)=(x,u(x))$ 满足定理 8.4，且
$$
J_m D\Gamma_u(x)=\sqrt{\det\bigl(I_m+Du(x)^{\mathsf T}Du(x)\bigr)} .
\tag{8.5}
$$
若 $u$ 是标量函数，右边简化为 $\sqrt{1+|\nabla u(x)|^2}$。因为在图中第一组坐标保留了 $x$，面积公式不必除去重复的覆盖。

**证明。** 图参数显然单射，其导数第一块是 $I_m$，故满列秩。对导数的两块做 Gram 乘积即为（8.5）。当 $k=1$ 时，$Du^{\mathsf T}Du$ 在 $\nabla u$ 的方向上特征值为 $|\nabla u|^2$，在正交补上为零；若 $\nabla u=0$ 则整个矩阵为零。因此行列式简化如上。

一个集合如果除去 $\mathscr H^m$ 零测集后，可被可数张从 $\mathbb R^m$ 的 Borel 子集出发的 Lipschitz 像覆盖，就称为**可数 $m$ 维整流**。上述光滑图具有这个性质：用可数个闭立方体覆盖参数域，每块导数有界且块是凸的，所以图参数在该块 Lipschitz。这只说明光滑图是整流集的基本例子，不把任意有限面积集合都视作这种图。

**例题 8.6（给一片带转动的曲面量面积）。** 取
$F(u,v)=(u\cos v,u\sin v,v)$，参数范围 $-1\le u\le1,\ 0\le v\le\pi$。求这片曲面的面积。

**解。** 第三坐标读出 $v$，前两坐标和 $(\cos v,\sin v)$ 做内积读出 $u$，故 $F$ 单射。两个导数列是 $(\cos v,\sin v,0)$ 与 $(-u\sin v,u\cos v,1)$，内积为零，平方长度分别为 $1$ 与 $1+u^2$。因此它们独立，$J_2 DF=\sqrt{1+u^2}$。由（8.3），面积是
$$
\pi\int_{-1}^1\sqrt{1+u^2}\,du
=\pi\bigl(\sqrt 2+\log(1+\sqrt 2)\bigr).
$$
若换成绕同一片曲面两遍的参数，导数仍可能处处满秩；单射性则不再成立，不能直接用（8.3）把两遍的参数积分当成曲面像的面积。更一般的面积与整流性理论见 [Federer《Geometric Measure Theory》](https://doi.org/10.1007/978-3-642-62010-2) 的整流性一章。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1（斜平面里两个方向并不正交）。** 取 $F(s,t)=(s+2t,\,2s-t,\,s+t)$，参数取 $[0,2]\times[0,3]$。算其 Gram 矩阵和归一化的平面面积 $\mathscr H^2$。解释为什么不能把两列的长度直接相乘作为倍率。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2（鞍面在圆盘上的面积）。** 对 $R>0$，求 $\{(x,y,x^2-y^2):x^2+y^2\le R^2\}$ 的 $\mathscr H^2$ 面积，并和投影圆盘的面积比较。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3（余维二的图不能照抄标量公式）。** 取 $u(s,t)=(s+t,\,2s-t)$，参数为单位正方形。计算它在 $\mathbb R^4$ 中的图的 $\mathscr H^2$。与把 $1+\operatorname{tr}(Du^{\mathsf T}Du)$ 开方当成倍率所得的数比较，指出漏掉了哪一项。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4（绕圆柱两遍）。** 对 $R,H>0$，令 $F(\theta,z)=(R\cos\theta,R\sin\theta,z)$，其中 $0<\theta<4\pi$、$0<z<H$。算 $\int J_2 DF$ 及其圆柱侧面图像的 $\mathscr H^2$，并解释为什么两数不同。把圆柱切开成单射参数片时，说明那条接缝为什么不贡献面积。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5（换参数不换面积）。** 设 $F$ 满足定理 8.4，且 $G:W\to U$ 为 $m$ 维开集间的 $C^1$ 微分同胚。证明
$J_m D(F\circ G)(y)=J_m DF(G(y))|\det DG(y)|$。然后用图面积公式及平面极坐标，求半径为 $R>0$ 的闭上半球曲面的 $\mathscr H^2$（不是半球体积）；说明极坐标接缝和赤道的处理。

</div>
