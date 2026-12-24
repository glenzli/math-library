# 第五十章　高阶 ECH 容量为什么恢复面积，而最优格路径本身又会逼近力矩区域的形状

上一章把凸 toric 域的 ECH 容量写成支撑函数长度的格点预算优化。这给了一个纯平面几何的入口：混合面积控制给定面积所需的长度，Pick 定理控制格点数相对 Euclidean 面积多出的边界项，而对放大的力矩区域进行格点内逼近可以构造接近最优的候选路径。本章将这些估计拼接得到任意凸力矩区域的有界容量误差，并进一步证明所有最优格多边形适当缩放后的 Hausdorff 极限，就是原力矩区域的面积正规化形状。

## 50.1 混合面积的等周型不等式

设 $\Omega$ 是上一章的紧凸下闭力矩区域，轴截距 $a,b>0$，记 $\mathcal A=|\Omega|>0$。对任意非退化下闭凸格多边形 $P$，上一章已经证明长度 $\ell_\Omega(P)=2V(P,\Omega)$。由平面 Brunn–Minkowski 不等式，

$$
 |P+t\Omega|^{1/2}\ge |P|^{1/2}+t\sqrt{\mathcal A}\qquad (t>0).
$$

两边平方并用混合面积展开 (49.3)，消去二次项得

$$
 \boxed{\ell_\Omega(P)\ge2\sqrt{\mathcal A\,|P|}.}
 \tag{50.1}
$$

对退化线段面积为零，式 (50.1) 显然仍成立。当 $P$ 有非空内部时，Brunn–Minkowski 的等号判据说明 (50.1) 取等当且仅当 $P$ 与 $\Omega$ 是平移等比体；理由是混合面积相等使 Minkowski 面积二次多项式亦对任意 $t>0$ 取 Brunn–Minkowski 等号。若 $P,\Omega$ 都在第一象限且包含原点并下闭，则在两个坐标上的最小值均为零，平移必须为零。因此等号体在归一面积下恰是同一个形状，而不是任意凸体。

这里的长度来自 ECH 格路径的支撑函数，不能将 (50.1) 替换成普通 Euclidean 周长的等周不等式；原 $\Omega$ 可能是矩形或截角多边形而不是球，等号体依赖 $\Omega$ 本身。

## 50.2 Pick 定理把格点数变成面积加边界项

对非退化格多边形 $P$，记 $B(P)$ 为边界上的格点数（共享顶点只计一次）。Pick 公式给

$$
 |P|=I(P)+\tfrac12B(P)-1,\qquad
 L(P)=I(P)+B(P)=|P|+\tfrac12 B(P)+1.
 \tag{50.2}
$$

设其轴截距为 $x,y\ge0$。一条格边的边界格段数为其两个整数坐标差的最大公因数；对路径边 $(u,-v)$，该数 $\gcd(u,v)\le u+v$，对坐标轴上两段的总格段数恰为 $x+y$。全部路径边的横纵坐标差和分别为 $x,y$，所以

$$
 B(P)\le2(x+y).
 \tag{50.3}
$$

同时由于 $\Omega$ 包含 $(a,0),(0,b)$，其每个路径边权 $h_\Omega(v,u)$ 都不小于 $av$，同样不小于 $bu$。因此 $\ell=\ell_\Omega(P)$ 满足

$$
 \ell\ge ay,\quad\ell\ge bx,\qquad
 \frac{B(P)}2\le x+y
              \le (1/a+1/b)\ell .
 \tag{50.4}
$$

记 $C=1/a+1/b$。取 $k\ge0$ 且 $L(P)=k+1$，结合 (50.1) 与 (50.2)–(50.4)，

$$
 k=|P|+B(P)/2\le \ell^2/(4\mathcal A)+C\ell .
 \tag{50.5}
$$

如果 $P$ 是退化轴线段（截距之一为零），则 $L(P)=x+y+1$，从 $\ell\ge ay,bx$ 仍得到 $k=x+y\le C\ell$，故 (50.5) 同样成立；原点情形显然成立。这样不会错误地对退化多边形使用 Pick 定理。

把 (50.5) 看作关于非负 $\ell$ 的二次不等式并求正根，对真正的容量最小路径即可得到

$$
 \boxed{c_k(X_\Omega)\ge
        2\bigl(\sqrt{\mathcal A k+\mathcal A^2 C^2}-\mathcal A C\bigr)
        \ge 2\sqrt{\mathcal A k}-2\mathcal A C.}
 \tag{50.6}
$$

较简单的最后一项在低序号可能是负的，但仍是正确下界；若需要总非负的较精确下界应采用前面的平方根形式。

## 50.3 格点内逼近给出统一上界

对任意 $r>0$，定义内逼近格多边形

$$
 P_r=\operatorname{conv}(r\Omega\cap\mathbb Z_{\ge0}^2).
$$

因 $r\Omega$ 凸且下闭，上一章的论证给 $P_r$ 下闭、格顶点、$P_r\subseteq r\Omega$，且 $P_r$ 的格点正是 $r\Omega$ 内的全部格点。由于混合面积包含单调及齐次性，

$$
 \ell_\Omega(P_r)=2V(P_r,\Omega)
     \le2V(r\Omega,\Omega)=2r\mathcal A.
 \tag{50.7}
$$

关键是无需精确计数也能保证足够多的格点。对任意 $u=(u_1,u_2)\in r\Omega$，向下取整 $\lfloor u\rfloor=(\lfloor u_1\rfloor,\lfloor u_2\rfloor)$ 逐分量不超过 $u$，故也在 $r\Omega$。于是 $r\Omega$ 被所有这些格点为左下角的单位闭方格覆盖。不同单位方格内部两两不交，故

$$
 L(P_r)=|r\Omega\cap\mathbb Z^2_{\ge0}|\ge |r\Omega|=r^2\mathcal A.
 \tag{50.8}
$$

令 $r=\sqrt{(k+1)/\mathcal A}$，则 $L(P_r)\ge k+1$。由上一章单格点削角引理可削减到恰 $k+1$，并在整个过程中保持长度不增；或直接用等价预算公式 (49.6)。结合 (50.7)，得到

$$
 \boxed{c_k(X_\Omega)\le2\sqrt{\mathcal A(k+1)}.}
 \tag{50.9}
$$

这个估计并不要求边界光滑、曲率非零或斜率无理，甚至不必写出 $P_r$ 的具体顶点。它同时说明，从凸力矩区域内枚举格点后取凸包的构造可以给容量近似的普适上界。

## 50.4 有界误差与四维辛体积恢复

**定理 50.1（一般凸 toric 域的格点容量首项）。** 对上一章的任意凸 toric 域，在所有整数 $k\ge1$ 有

$$
 \boxed{-2\mathcal A\left(\frac1a+\frac1b\right)
 \le c_k(X_\Omega)-2\sqrt{\mathcal A k}
 \le2\sqrt{\mathcal A}(\sqrt{k+1}-\sqrt k).}
 \tag{50.10}
$$

特别地 $c_k=2\sqrt{\mathcal A k}+O(1)$ 且

$$
 \lim_{k\to\infty}\frac{c_k(X_\Omega)^2}{k}
       =4\mathcal A=4\operatorname{Vol}(X_\Omega).
 \tag{50.11}
$$

**证明。** 直接结合 (50.6) 与 (50.9)。两端误差在 $k\ge1$ 上均有界，容量除以 $\sqrt k$ 趋 $2\sqrt{\mathcal A}$，再平方得到极限，最后的体积等式来自上一章力矩坐标的辛换元。证毕。

这条证明只调用一般凸 toric 域格路径 ECH 公式以及平面凸几何和 Pick 定理。它不是一般星形辛域容量体积定理的证明；非 toric 域没有在这里使用的格路径优化结构。

对于椭球和双圆盘的次领先项，前几章已经有显式公式和有理、无理区别。这里统一的误差界只给定量的 $O(1)$，不声称误差序列一定收敛。例如正方双圆盘已知次领先项振荡，仍完全符合 (50.10)。要区分更细的次领先极限，需要更准确控制边界格点、最优路径附近的形状和算术斜率，本文不从这个粗界推断一般存在第二项。

## 50.5 最小路径的面积和 Hausdorff 形状极限

对每个整数 $k\ge1$，任选 (49.2) 的一个最小路径 $\Lambda_k$，记围成的凸格多边形为 $P_k$，费用 $\ell_k=c_k(X_\Omega)$。证明一个比首项更几何的结论：

**定理 50.2（最优格多边形的正规化极限）。** 当 $k\to\infty$ 时，

$$
 \boxed{\frac{|P_k|}{k}\longrightarrow1,\qquad
         k^{-1/2}P_k\ \xrightarrow{\rm Hausdorff}\
                         \mathcal A^{-1/2}\Omega.}
 \tag{50.12}
$$

结论对任意选择的最小路径序列成立，即使每个固定 $k$ 存在多个不同最小路径。

**证明。** 从 (50.9) 有 $\ell_k=O(\sqrt k)$，再由 (50.4) 得截距 $x_k,y_k=O(\sqrt k)$。当 $k$ 足够大，$P_k$ 不可能是退化线段：此时 $k=x_k+y_k$，与 $O(\sqrt k)$ 矛盾。因此从某序号起是非退化格多边形，Pick 公式和 (50.3) 给

$$
 |P_k|=k-\tfrac12B(P_k)=k-O(\sqrt k),\qquad |P_k|\le k.
$$

第一条结论由此成立。设 $Q_k=k^{-1/2}P_k$，所有 $Q_k$ 都为包含原点的紧凸下闭区域，并一致包含在某有界矩形内。由 Blaschke 选择定理（有界凸集族的 Hausdorff 子列紧性），任意子序列都有 Hausdorff 收敛子列，记极限为 $Q$。凸性、包含原点、第一象限下闭性都在此极限下保持：例如对 $v\in Q$ 可取 $v_k\in Q_k$ 趋 $v$，若 $0\le u\le v$，令 $u_k$ 在各坐标取 $\min(u_i,(v_k)_i)$，便有 $u_k\in Q_k$ 且 $u_k\to u$，故 $u\in Q$。

由凸面积的 Hausdorff 连续性，$|Q|=\lim|Q_k|=1$，因此非退化。混合面积连续性和齐次性给

$$
 2V(Q,\Omega)=\lim \ell_\Omega(Q_k)
                =\lim\frac{\ell_k}{\sqrt k}=2\sqrt{\mathcal A}.
$$

故 $Q$ 恰达到 (50.1) 的等号；由 Brunn–Minkowski 等号刚性，$Q$ 为 $\Omega$ 的平移等比体。两者均含原点并位于第一象限，逐坐标最小值相同为零，所以平移为零；面积条件 $|Q|=1$ 迫使比例为 $\mathcal A^{-1/2}$。因此每个收敛子列唯一可能的极限为 $\mathcal A^{-1/2}\Omega$，由此前的预紧性推出整个序列收敛。证毕。

注意形状极限没有断言最小格路径必须恰是某个整数放大 $\Omega$ 的凸包，也没有给最优路径与该形状的 Hausdorff 误差速率。它表明宏观形状的优化机制就是混合面积等号刚性，格点边界项保留的是更小尺度的整数变化。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 给 $\Omega$ 轴截距 $a=2,b=3$，面积 $\mathcal A=5$，使用 (50.6)、(50.9) 对 $k=100$ 给显式容量双边界，并写首项平方除序号的极限。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 对矩形 $\Omega=[0,a]\times[0,b]$ 与矩形格多边形 $P=[0,x]\times[0,y]$，直接由 Minkowski 和的面积计算混合面积长度。说明 (50.1) 中等号当且仅当两个矩形相似（轴对齐的同一比例）。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 对一个凸整路径从 $(0,4)$ 依次到 $(3,3)$、$(5,1)$、$(5,0)$，假设以坐标轴围成的多边形为 $P$。计算边界格点数及面积，再用 Pick 公式求全部格点数，并核对 (50.3) 的界。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 说明为什么对大 $k$ 的最优路径不可能完全位于一条坐标轴上。进而用 (50.3)–(50.4) 推出最优多边形的相对面积误差 $1-|P_k|/k=O(k^{-1/2})$，无需证明完整 Hausdorff 极限。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 若 $\Omega$ 为截距各为 $2,8$ 的力矩三角形，计算其 $\mathcal A$，写出 (50.12) 中最终面积一的极限形状的轴截距。说明何以这一结论不等于每个有限 $k$ 的最小格路径都是单条斜边。

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
