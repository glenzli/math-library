# 第四十三章　把局部指定的值变成全域的全纯函数

若要把 $p$ 排除出紧集 $K$ 的全纯凸包，理想的函数是在 $p$ 取一、在 $K$ 上很小。一个光滑截断马上就能做到，却不是全纯的。修正的要点是让 $\bar\partial$ 方程的解在 $p$ 必须消失，又在 $K$ 上足够小：同一个积分权重中，两个不同的部分分别承担这两件事。

## 43.1　从光滑小域取极限

**命题 43.1。** 设域 $D\subset\mathbb C^n$ 有连续 psh 穷竭，$\phi\in C^2(D,\mathbb R)$ 满足 $\mathcal L_\phi(z;\xi)\ge\|\xi\|_2^2$。对任意在 $L^2(D,e^{-\phi})$ 内且弱 $\bar\partial$ 闭的 $(0,1)$ 形式 $f$，存在函数 $u$ 使 $\bar\partial u=f$ 在分布意义成立，且
$$
       \int_D |u|^2 e^{-\phi}\,\mathrm dV
          \le\int_D |f|^2e^{-\phi}\,\mathrm dV .
\tag{43.1}
$$

**证明。** 由第四十章选一个光滑严格 psh 穷竭 $\psi$。这里使用 **Sard 定理**的经典一维值域版本：对实欧氏开集上的 $C^\infty$ 实值函数，临界值组成的集合 Lebesgue 测度为零（外部输入，见 [Milnor，《Topology from the Differentiable Viewpoint》，“The theorem of Sard and Brown” 一节](https://press.princeton.edu/books/paperback/9780691048338/topology-from-the-differentiable-viewpoint)）。于是可取递增趋于无穷的正则值 $a_j$，$D_j=\{\psi<a_j\}$ 穷竭 $D$。每个 $D_j$ 相对紧且有光滑边界，定义式 $\psi-a_j$ 的 Levi 型在全空间正定，所以其边界 Levi 拟凸。此处不需各 $D_j$ 连通。

把第四十二章推论 42.2 用到 $D_j$，权重在 $\overline D_j$ 的邻域内为 $C^2$，取 $c=1$ 得到弱解 $u_j$ 及统一范数界 $\|u_j\|_{\phi,D_j}\le\|f\|_{\phi,D}$。把 $u_j$ 仅作为平方可积函数在域外补零，得 $L^2(D,e^{-\phi})$ 有界列；并不声称补零后仍在全域解方程。取弱收敛子列，极限 $u$ 的范数由弱下半连续性仍受同一上界约束。对紧支撑测试形式，支撑及其小邻域最终全在 $D_j$ 内，因此弱方程可以在该测试上取极限，得到 $\bar\partial u=f$。分布测试与弱 $L^2$ 极限相容，因为在测试支撑上权重正而有界，并可将权重的倒数并入配对。$\square$

## 43.2　用一份权重迫使两个不同位置出现不同的行为

固定非空紧集 $K\subset D$，取 $p\in D$ 满足 $\psi(p)>\max_K\psi$，仍用前节的光滑严格 psh 穷竭。选实数
$$
       \max_K\psi<a<b<\psi(p).
$$
取 $K$ 的紧邻域 $K'\subset\{\psi<a\}$，使每个 $q\in K$ 都有统一的小闭欧氏球留在 $K'$ 内。取光滑截断 $\chi$，紧支撑于 $\{\psi>b\}$ 内，且在 $p$ 的小邻域等于一。记 $f=\bar\partial\chi$，则 $f$ 弱闭，其紧支撑既离开 $p$ 又离开 $K'$。对整数 $m\ge1$ 及 $0<\varepsilon\le1$，用光滑权重
$$
 \phi_{m,\varepsilon}(z)=m\psi(z)+\|z\|_2^2
                 +n\log(\|z-p\|_2^2+\varepsilon^2).
\tag{43.2}
$$
最后一项 psh，由第七章例 7.3 可见。中间项贡献恒等型，所以命题 43.1 适用。由于 $f$ 的支撑上 $\psi>b$，且距 $p$ 有正下界，存在常数 $C$ 与 $m,\varepsilon$ 均无关，使
$$
 \int_D |f|^2e^{-\phi_{m,\varepsilon}}\,\mathrm dV
        \le Ce^{-mb}.
\tag{43.3}
$$
因此可得相同范数控制的解 $u_{m,\varepsilon}$。

固定 $m$，最后让 $\varepsilon$ 趋零。因 $\phi_{m,\varepsilon}\le\phi_{m,1}$，$u_{m,\varepsilon}$ 在较松的空间 $L^2(e^{-\phi_{m,1}})$ 中一致有界，取一条 $\varepsilon\downarrow0$ 的弱收敛子列，极限为 $u_m$，仍满足弱方程。对固定 $0<\delta\le1$，当 $\varepsilon\le\delta$ 时同一估计也控制 $L^2(e^{-\phi_{m,\delta}})$ 的范数。这个空间的权与 $e^{-\phi_{m,1}}$ 的比值在 $1$ 与 $\delta^{-2n}$ 之间，所以在原空间弱收敛也可用于这一等价范数的下半连续性。随后令 $\delta\downarrow0$，用单调收敛得到
$$
 \int_D |u_m(z)|^2 e^{-m\psi(z)-\|z\|_2^2}
               \|z-p\|_2^{-2n}\,\mathrm dV(z)\le Ce^{-mb}.
\tag{43.4}
$$

由于 $\bar\partial(\chi-u_m)=0$，$F_m=\chi-u_m$ 有全纯代表。这条弱方程的结论可直接在内部核实：在更小的开集卷积逼近局部 $L^2$ 函数，卷积后光滑而 $\bar\partial=0$；用小球的全纯函数平方平均估计，$L^2$ 逼近列在更小紧集上一致 Cauchy，所得全纯极限与原弱函数几乎处处相等。平方平均估计可沿复直线先用 $|h|^2$ 的次平均不等式，再对单位方向与半径积分取得。

在 $p$ 附近 $\chi=1$，所以 $u_m$ 本身也有全纯代表。如果 $u_m(p)\ne0$，$|u_m|$ 在一个小球内有正下界，从 (43.4) 读出径向积分至少有 $\int_0^\eta r^{2n-1}r^{-2n}\,\mathrm dr$ 的发散，矛盾。因此 $u_m(p)=0$，即 $F_m(p)=1$。而在 $K'$ 的邻域可选取 $\chi=0$，$u_m$ 在那里全纯；在 $K'$ 上 $\psi\le a$，(43.4) 中除 $e^{-m\psi}$ 以外的权重有一统一的正下界。于是
$$
       \int_{K'}|u_m|^2\,\mathrm dV\le C' e^{-m(b-a)} .
$$
再对 $K$ 上各点用半径统一的小球平方平均估计，得 $\|F_m\|_K=\|u_m\|_K\to0$。一个权重把两点要求分开了：对数项迫使 $p$ 的值为零，$m\psi$ 则放大支撑处与 $K$ 的能量差。

## 43.3　Levi 问题的结论

**定理 43.2。** 一个域 $D\subset\mathbb C^n$ 是全纯域，当且仅当它有连续 psh 穷竭。

**证明。** 全纯域到 psh 穷竭的方向已在第三十六至三十九章给出。反之，选光滑严格 psh 穷竭 $\psi$。对任何非空紧集 $K\subset D$，上一节说明每个 $\psi(p)>\max_K\psi$ 的点 $p$ 都能被某个 $F_m$ 排除出 $\widehat K_D$，所以
$$
 \widehat K_D\subset\{\psi\le\max_K\psi\}.
$$
右边是域内紧集，左边相对闭，故凸包紧。第三十七章 Cartan–Thullen 判据现在给 $D$ 是全纯域。$\square$

本章的全局结论由内域的边界恒等式、Hörmander 的图范数逼近、Sard 正则值和弱极限接起来。它也解释了为什么只知道每个点附近可解 $\bar\partial$ 不够：若解在 $K$ 附近没有定量控制，就无法进行凸包分离。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 计算 $\log(\|z-p\|_2^2+\varepsilon^2)$ 的 Levi 型，并验证其非负。对于 $\varepsilon>0$，它在每个非零方向上是否严格为正？

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 设在 $p$ 附近全纯的非零函数 $u$ 的总消失阶为 $k$，令 $\beta\ge0$。证明
$$
       \int_{\|z-p\|_2<r}|u(z)|^2\|z-p\|_2^{-2\beta}\,\mathrm dV(z)
$$
在足够小的 $r>0$ 下有限，当且仅当 $k>\beta-n$。提示：用非零的最低阶齐次项，在一个固定方向邻域内给出下界。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 在 43.2 节若 $b-a=1/3$，且已得到 $\|F_m\|_K\le 4e^{-m(b-a)/2}$，给出使右端严格小于 $1/10$ 的最小整数 $m$。为什么这里指数里的 $1/2$ 不能随意去掉？

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 设 $D$ 拟凸，给定有限个两两不同的点 $p_1,\ldots,p_\ell\in D$ 与指定值 $b_1,\ldots,b_\ell\in\mathbb C$。用截断与求和的对数权重说明可找到 $F\in\mathcal O(D)$ 满足 $F(p_j)=b_j$。这道题要求演示权重如何同时迫使各点的修正量为零，不用插值多项式作为替代证明。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 设闭 $(0,1)$ 形式 $f$ 在拟凸域中光滑，但未假定它平方可积。用增长足够快的凸递增函数 $\lambda$，使 $\phi=\lambda(\psi)+\|z\|_2^2$ 适合命题 43.1，从而给出光滑全局解。说明怎样从弱解得到光滑性。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
