# 第五十六章　从光滑超曲面延拓全纯函数与射影截面

在一张隐函数图里，全纯函数可以沿法向保持常数，从超曲面延拓出去。把许多这样的局部延拓用单位分解接起来，沿超曲面的值没错，却会失去全纯性。这里的关键不在于让误差小一点，而在于让它能够被超曲面的方程整除：除后解一次 $\bar\partial$，再乘回方程，就能修正全纯性而不碰原先的值。射影情形还要比较各张仿射图的修正，前一章的上同调计算正好量出了那一步的障碍。

## 56.1　接缝的误差能够除以方程

**定理 56.1（光滑全局主零集上的延拓）。** 设 $D\subset\mathbb C^n$（$n\ge1$）是拟凸域，$f\in\mathcal O(D)$ 不恒为零，且沿 $X=\{f=0\}$ 有 $df(p)\ne0$ 对每个 $p\in X$ 成立。则任意全纯函数 $h:X\to\mathbb C$ 都是某个 $H\in\mathcal O(D)$ 的限制。两个延拓相差 $fG$，其中 $G\in\mathcal O(D)$；乘上 $f$ 的任一此类修正也不改限制。若 $X$ 为空，延拓可取零，而任意全纯函数都可除以不消失的 $f$。

**证明。** 假设 $X\ne\varnothing$。沿 $X$ 用全纯坐标 $(t,z')$ 使 $t=f$，把 $h$ 写成 $h(0,z')$，在小积域上保持它与 $t$ 无关，得到局部全纯延拓 $h_j$。用这些邻域和 $D\setminus X$ 覆盖 $D$，在后一类开集上取零。取从属于覆盖的光滑局部有限单位分解 $\rho_j$，令 $\widetilde h=\sum_j\rho_j h_j$，每项在其支撑外作零延。它光滑并在 $X$ 上等于 $h$。

固定一点 $p\in X$ 并选一份全纯延拓 $h_*$。由局部有限性和从属性，缩小 $p$ 的邻域后，只有有限个支撑可能与之相交，且这些支撑对应的开集都含 $p$；可进一步缩到它们和 $h_*$ 的共同定义域。每个相关差 $h_j-h_*$ 在 $X$ 上为零，所以在 $t=f$ 坐标中按 $t$ 展开得 $h_j-h_*=f g_j$，其中 $g_j$ 全纯。因而局部有
$$
       \widetilde h=h_*+f\sum_j\rho_j g_j,\qquad
       \bar\partial\widetilde h=f\,\bar\partial\!\left(\sum_j\rho_jg_j\right).
\tag{56.1}
$$
于是 $D\setminus X$ 上的 $(0,1)$ 形式 $\eta=\bar\partial\widetilde h/f$ 光滑地延伸过 $X$。各个局部延伸相合，因为它们在稠密的补集上已经相同。补集上 $\bar\partial\eta=0$ 由 $f$ 全纯和 $\bar\partial^2=0$ 得到，沿 $X$ 也因光滑性而成立。

用[第四十八章](48_higher_dolbeault_solvability_and_regularities.md)的拟凸域光滑 Dolbeault 求解，选 $u\in C^\infty(D)$ 使 $\bar\partial u=\eta$。此时
$$
                         H=\widetilde h-fu
\tag{56.2}
$$
满足 $\bar\partial H=0$ 且 $H|_X=h$，故是所求全纯延拓。若两个延拓之差为 $Q$，则 $Q/f$ 在补集全纯，在 $X$ 附近按 $t=f$ 的 Taylor 展开同样可全纯延伸；相容性给全局 $G$。最后，任意 $fG$ 都在 $X$ 上消失。这一证明要用的不是任何光滑函数在 $X$ 上消失就能除以 $f$，而是组成 $\widetilde h$ 的那些**全纯**延拓的差首先能除。

## 56.2　仿射延拓之间还差一个射影问题

设 $n\ge2$，$X=\{F=0\}$ 是 $\mathbb P^n$ 中由非零 $d\ge1$ 次齐次式给出的非空光滑超曲面。将同一个齐次式看成 $\mathcal O(d)$ 的全局截面，记为 $\mathbf F$。对任意整数 $m$，记 $H^0(Y,L)$ 为复流形 $Y$ 上全纯线丛 $L$ 的全局全纯截面空间。

**定理 56.2（射影超曲面截面的限制）。** 在上述假设下，以下全局截面列正合：
$$
 0\longrightarrow H^0(\mathbb P^n,\mathcal O(m-d))
 \xrightarrow{\ \times\mathbf F\ } H^0(\mathbb P^n,\mathcal O(m))
 \xrightarrow{\ \mathrm{res}\ } H^0(X,\mathcal O(m)|_X)
 \longrightarrow 0 .
\tag{56.3}
$$

**证明。** 第一箭头单射，因为 $\mathbf F$ 在稠密补集不消失。若一个全局截面限制为零，在每一张仿射图的标架里用定理 56.1 的整除论证除以局部方程；换图时商变换为 $\mathcal O(m-d)$ 的系数，其在补集上已由唯一的除法给定，故粘成全局商截面。反向包含显然。

为证右端满射，给定 $s\in H^0(X,\mathcal O(m)|_X)$。在每个标准仿射图 $U_i\simeq\mathbb C^n$ 上，用定理 56.1 延拓局部系数，得到 $r_i\in H^0(U_i,\mathcal O(m))$，使 $r_i|_X=s|_{U_i\cap X}$。重叠处 $r_j-r_i$ 限制为零，可同样在局部除以 $\mathbf F$，得 $a_{ij}$：
$$
                   r_j-r_i=\mathbf F a_{ij},\qquad
                   a_{ij}\in H^0(U_i\cap U_j,\mathcal O(m-d)).
\tag{56.4}
$$
商在重叠域的补集唯一确定，故局部商确实粘成该域上的截面。在三重交集上各差的交替和为零，由乘 $\mathbf F$ 单射知 $\delta a=0$。[第五十五章](55_cech_cohomology_of_projective_line_bundles.md)计算的是恰好这套标准覆盖，其一阶 Čech 上同调对 $n\ge2$ 的任意 $\mathcal O(m-d)$ 都为零，所以有局部截面 $b_i$ 使 $a_{ij}=b_j-b_i$。现在 $r_i-\mathbf F b_i$ 在重叠处相等，粘成全局截面，且在 $X$ 上仍为 $s$。这就证明满射，不必事先调用固定覆盖与一般层上同调的比较定理。

## 56.3　能够全局延拓，也知道多项式的关系

取非负 $m$。第五十章将 $H^0(\mathbb P^n,\mathcal O(m))$ 认作 $m$ 次齐次多项式，故限制到 $X$ 后没有遗漏；两式若给同一截面，其差就是 $F$ 乘一个 $m-d$ 次齐次式。当 $m<d$，这个次数为负，因而没有非零关系。例如一张光滑二次曲面上的线性截面正好来自四个齐次坐标的线性组合，不需要补任何仅定义在曲面上的线性截面。若 $m=0$，(56.3) 还告诉我们 $X$ 的全局全纯函数只有常数。不同连通分支的指示函数若存在便是局部常数，也是全纯的；因此 $X$ 连通。这一结论同时解决了下一章对平面射影曲线讨论零点数时的连通性前提。

## 习题

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 在 $\mathbb C^2$ 设 $X=\{y=x^2\}$。找出 $X$ 上函数 $h(x,x^2)=e^x+x^3$ 的两个不同的整函数延拓；再用直线积分公式直接证明，限制为零的任意整函数 $B(x,y)$ 都可除以 $y-x^2$，商仍是整函数。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 在含 $X=\{t=0\}$ 的局部坐标图上，设两份全纯延拓满足 $h_1-h_2=tg$，$g$ 全纯，令 $\widetilde h=\chi h_1+(1-\chi)h_2$，其中 $\chi$ 是光滑函数。直接计算 $\bar\partial\widetilde h/t$，检查它光滑且闭。找一个不借助全局求解的显式局部修正。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 设 $X=\{xy=1\}\subset\mathbb C^2$，用 $x$ 将 $X$ 与 $\mathbb C^*$ 识别。给定任意全纯 $a:\mathbb C^*\to\mathbb C$，将其 Laurent 级数拆成两份整函数，用它们显式给出 $a(x)$ 在 $X$ 上的整函数延拓。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 平面光滑二次曲线 $C$ 的 $\mathcal O(m)|_C$ 有多少线性独立的全局截面（所有整数 $m$）？先用 (56.3) 计算，再对 $Z_0 Z_2=Z_1^2$ 用其 $\mathbb P^1$ 参数化核对。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 若 $S\subset\mathbb P^3$ 是光滑四次超曲面，计算 $\dim H^0(S,\mathcal O(3)|_S)$ 与 $\dim H^0(S,\mathcal O(4)|_S)$。说明为什么后一空间的四次单项式限制之间恰多出一条线性关系。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
