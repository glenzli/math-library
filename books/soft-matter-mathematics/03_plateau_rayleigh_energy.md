# 第三章　细长圆柱液柱为什么偏爱某些波长

想象一股细细的水流。在尚未断开的那一段，它差不多像一根圆柱。先把流动搁在一边，在纸上给圆柱画一串交替的鼓包和细腰。两幅图可以画得一样高、一样低，只是第一幅的鼓包挨得很近，第二幅隔得很远。如果鼓包多出来的液体必须全从细腰借来，哪一种排法更省表面能？只量最高处和最低处不够，因为两幅图的坡度不同。前一章是在重力和表面张力共同作用下，问静止液面怎样从墙边过渡到远处。这里去掉墙和重力，把一段起伏接到下一段。我们要比较的是同样长、装着同样多液体的一段液柱，而不是比较哪一段先断开。

## 3.1 平均半径不变，液量却变了

**定义 3.1（单周期液柱）。** 给定参考半径 $R>0$ 和轴向周期 $L>0$。液柱由正的、实值的 $L$ 周期 $C^1$ 函数 $r$ 描述：在轴向坐标 $z$ 处，液体截面是以轴为中心、半径为 $r(z)$ 的圆盘。一个周期内的液体体积固定为 $V_0=\pi R^2L$，即参考圆柱的体积。周期两端只是重复单元的接缝，不是两张额外的液面。

沿用第 2.1 节的表面能关系：对同一个液体与外相的界面，若表面张力处处为同一常数 $\gamma>0$，界面能就是面积乘以 $\gamma$。这里不计重力或其他能量，只比较一个周期内的 $E[r]=\gamma A[r]$。体积由圆盘截面积积分得到。侧面积则要用母线弧长元 $\sqrt{1+r'(z)^2}\,dz$：母线方向与周向正交，弧长元乘以周长 $2\pi r(z)$ 给出面积元。因此
$$
V[r]=\pi\int_0^L r(z)^2\,dz,\qquad
A[r]=2\pi\int_0^L r(z)\sqrt{1+r'(z)^2}\,dz.
$$
参考圆柱的面积和能量分别为 $A_0=2\pi RL$ 和 $E_0=\gamma A_0$。

记 $\langle h\rangle=L^{-1}\int_0^L h(z)\,dz$，并用无量纲函数 $u=r/R-1$ 表示相对半径的改变量。体积条件是下面这个**精确等式**：
$$
\frac{V[r]}{V_0}=\langle(1+u)^2\rangle=1
\quad\Longleftrightarrow\quad
2\langle u\rangle+\langle u^2\rangle=0.
\tag{3.1}
$$
这就是朴素画法出错的地方。若只画 $u(z)=\varepsilon\cos(2\pi z/L)$，凸出和凹入在平均半径上正好抵消，但体积变成 $V_0(1+\varepsilon^2/2)$。截面积按半径的平方算；只要扰动不为零，保体积就要求平均半径略小于 $R$。

更一般地，若 $u_\varepsilon=\varepsilon f+\varepsilon^2g+o(\varepsilon^2)$，余项对 $z$ 一致，则把它代入 (3.1)，比较一次项和二次项，得到 $\langle f\rangle=0$ 和 $\langle g\rangle=-\langle f^2\rangle/2$。这只规定了二阶修正的平均值。为了不把截断式误当成严格保体积的形状，可以直接取
$$
c_\varepsilon=\sqrt{1-\varepsilon^2\langle f^2\rangle},
\qquad
r_\varepsilon(z)=R\bigl(c_\varepsilon+\varepsilon f(z)\bigr).
\tag{3.2}
$$
这里 $f$ 是任意实值、零平均的 $L$ 周期 $C^1$ 函数。对充分小的实数 $\varepsilon$，根号有定义，而且 $c_\varepsilon+\varepsilon f$ 一致趋于 $1$，因而为正。它的平方平均恰为 $c_\varepsilon^2+\varepsilon^2\langle f^2\rangle=1$。若 $f=0$，这族形状始终是圆柱。

## 3.2 省下的周长与付出的坡度

保体积使平均周长变小，但有坡度的侧面比沿轴量出来的更长。面积的二阶变化要把这两笔账一起算。为了随后比较不止一种波形，余项也要能用同一把尺子控制。

**命题 3.2（保体积的二阶面积）。** 固定 $R,L,\gamma>0$。对定义 3.1 中任意正的、$L$ 周期 $C^1$ 保体积半径 $r$，令
$$
u=r/R-1,\qquad X=\langle u^2\rangle,\qquad
D=R^2\langle(u')^2\rangle,\qquad
\delta=\|u\|_\infty+R\|u'\|_\infty,
$$
其中上确界范数在一个周期上取。若 $\delta\le 1$，则
$$
\frac{E[r]-E_0}{E_0}=\frac{D-X}{2}+\mathcal R,
\qquad |\mathcal R|\le\delta D.
\tag{3.3}
$$
特别地，对任意固定的实值、零平均的 $L$ 周期 $C^1$ 函数 $f$，(3.2) 给出的精确保体积族满足
$$
\frac{E[r_\varepsilon]-E_0}{E_0}
=\frac{\varepsilon^2}{2}Q[f]+O(|\varepsilon|^3),
\qquad Q[f]=R^2\langle(f')^2\rangle-\langle f^2\rangle.
\tag{3.4}
$$

**证明。** 置 $s=R^2(u')^2$。由定义 3.1 的面积公式，$E[r]/E_0=\langle(1+u)\sqrt{1+s}\rangle$。对 $s\ge0$，将根号有理化可得
$$
\sqrt{1+s}=1+\frac{s}{2}+B(s),\qquad
B(s)=-\frac{s^2}{2(1+\sqrt{1+s})^2},\qquad
|B(s)|\le\frac{s^2}{8}.
$$
乘上 $1+u$ 再取平均。由 (3.1)，一次出现的 $\langle u\rangle$ 恰是 $-X/2$；而 $\langle s\rangle/2=D/2$。剩下两项是 $\langle us\rangle/2$ 和 $\langle(1+u)B(s)\rangle$。由于 $|u|\le\delta$、$s\le\delta^2$ 且 $|1+u|\le2$，两项的绝对值之和不超过
$$
\left(\frac{\delta}{2}+\frac{\delta^2}{4}\right)D\le\delta D.
$$
这证明了 (3.3)。对 (3.2)，有 $c_\varepsilon-1=-\varepsilon^2\langle f^2\rangle/2+O(\varepsilon^4)$。由于 $\langle f\rangle=0$，$X=\varepsilon^2\langle f^2\rangle+(c_\varepsilon-1)^2$，而 $D=\varepsilon^2R^2\langle(f')^2\rangle$。此时 $\delta=O(|\varepsilon|)$，代入 (3.3) 即得 (3.4)。

二阶系数不取决于我们恰好用了 (3.2) 的平方根修正。若另一族精确保体积的形状满足 $u_\varepsilon/\varepsilon\to f$，且函数与一阶导数都一致收敛，那么 (3.3) 除以 $\varepsilon^2$ 后仍趋于 $Q[f]/2$。式中负的那笔账来自平均半径的减小，正的那笔账来自母线的倾斜。现在可以问：把同样高的起伏拉得多开，负项才会占上风？

## 3.3 分界恰好是一圈周长

**命题 3.3（单一波长的阈值）。** 在定义 3.1 的条件下，任取正整数 $n$ 和实数相位 $\phi$，令 $\lambda=L/n$，并在 (3.2) 中取 $f(z)=\cos(2\pi z/\lambda+\phi)$。沿此族形状，相对能量变化的二次系数为
$$
\frac14\left[\left(\frac{2\pi R}{\lambda}\right)^2-1\right].
$$
所以当 $\lambda>2\pi R$ 时，对充分小的非零 $\varepsilon$，能量下降；当 $\lambda<2\pi R$ 时，能量上升；当 $\lambda=2\pi R$ 时，二次系数为零。

**证明。** 一个周期单元里恰有 $n$ 个完整波形，因此 $f$ 的平均为零，余弦平方与正弦平方的平均都为 $1/2$。求导给出 $\langle(f')^2\rangle=(2\pi/\lambda)^2/2$，而 $\langle f^2\rangle=1/2$。代入命题 3.2 的 (3.4) 便得到所述系数。系数非零时，将余项除以 $\varepsilon^2$，所得量趋于零，所以充分小的非零振幅下，实际能量变化与系数同号。

**例题 3.4（同一单元里放一个波还是两个波）。** 取 $R,\gamma>0$，令 $L=3\pi R$。按 (3.2) 分别放入一个和两个完整余弦波，比较它们在同样小的非零 $|\varepsilon|$ 下与参考圆柱的能量。

**解。** 两种波的最大与最小半径之差都是 $2R|\varepsilon|$，保体积所用的常数也相同，因为 $\langle f^2\rangle$ 都是 $1/2$。差别在坡度。一个波时，$\lambda=3\pi R$，命题 3.3 给出的二次系数为 $(4/9-1)/4=-5/36$，能量降低。两个波时，$\lambda=3\pi R/2$，二次系数变为 $(16/9-1)/4=7/36$，能量升高。轴向波长虽与圆周长比较，却不是沿圆周量出来的波。

## 3.4 不规则的起伏也受周期限制

不是每条液柱都能用一个余弦描述。短周期内会不会有某种更巧妙的起伏，既避开陡坡又降低能量？要排除这种可能，不能只逐个检查正弦波，需要一个对所有允许形状都有效的估计。

**定理 3.5（固定周期内的能量比较）。** 固定 $R,L,\gamma>0$，只比较定义 3.1 中的保体积半径。用命题 3.2 的 $\delta$ 衡量扰动大小，并令 $Q$ 如 (3.4)，其方向 $f$ 为实值、零平均的 $L$ 周期 $C^1$ 函数。那么：

1. 若 $L<2\pi R$，圆柱是严格局部能量极小值：存在 $\delta_0>0$，使每个满足 $0<\delta<\delta_0$ 的允许半径都有 $E[r]>E_0$。
2. 若 $L=2\pi R$，每个允许方向都满足 $Q[f]\ge0$，且等号恰在 $f(z)=a\cos(2\pi z/L)+b\sin(2\pi z/L)$ 时成立，其中 $a,b$ 为任意实数，包括同时为零。
3. 若 $L>2\pi R$，则任给 $\eta>0$，都有 $\delta<\eta$ 的允许半径使 $E[r]<E_0$。

**证明。** 令 $k=2\pi/L$。先证零平均的 $L$ 周期 $C^1$ 函数 $f$ 满足
$$
\langle(f')^2\rangle\ge k^2\langle f^2\rangle.
\tag{3.5}
$$
函数 $f(z)-f(z+L/2)$ 平移半个周期就变号。由连续性，它有一个零点 $a_*$。令 $g=f-f(a_*)$，则 $g$ 在 $a_*$、$a_*+L/2$、$a_*+L$ 三处都为零。这样就能在两个半周期上分别比较 $g$ 与一段正弦。

在这两段的内部，取 $q(z)=k\cot(k(z-a_*))$。由 $q'+q^2=-k^2$，
$$
(g'-qg)^2=(g')^2-k^2g^2-(qg^2)'.
$$
在每段先避开端点积分，再取极限。由于 $g$ 在端点为零且导数有界，$|g|$ 至多是到端点距离的常数倍；$|q|$ 至多是该距离倒数的常数倍。因此 $qg$ 有界，边界项 $qg^2$ 趋于零。把两段积分相加，利用平方非负和 $\langle f\rangle=0$，得到
$$
\langle(f')^2\rangle\ge k^2\langle g^2\rangle
=k^2\bigl(\langle f^2\rangle+f(a_*)^2\bigr).
$$
若 (3.5) 取等号，就有 $f(a_*)=0$，且两个开区间上连续的平方项都为零。于是 $g/\sin(k(z-a_*))$ 在各段内为常数。在共同端点，正弦的导数为 $-k\ne0$；$g'$ 连续迫使两个常数相同。因此 $f$ 是基频正弦与余弦的线性组合。反过来，对这样的组合，正弦、余弦的平方平均都为 $1/2$，乘积平均为零，直接算得 (3.5) 取等号。这也证明了 $kR=1$ 时关于 $Q$ 的结论。

现在设 $L<2\pi R$，记 $\mu=(kR)^2>1$。把 (3.5) 用于 $u-\langle u\rangle$，它与 $u$ 有相同导数，且平均为零。由 (3.1) 和 $X\le\delta^2$，
$$
D\ge\mu\bigl(X-\langle u\rangle^2\bigr)
=\mu(X-X^2/4)\ge\mu(1-\delta^2/4)X.
$$
当 $\delta<1/2$ 时，命题 3.2 的 (3.3) 给出
$$
\frac{E[r]-E_0}{E_0}
\ge \left[\left(\frac12-\delta\right)\mu(1-\delta^2/4)-\frac12\right]X.
$$
方括号在 $\delta=0$ 时等于 $(\mu-1)/2>0$，故对充分小的 $\delta$ 仍为正。非圆柱的连续半径有 $X>0$。这给出了对所有允许形状都有效的同一个小邻域。最后，若 $L>2\pi R$，取命题 3.3 中 $n=1$ 的精确保体积族。其波长就是 $L$，能量降低，且 $\delta$ 随 $\varepsilon$ 趋零。这证明了第三条。

## 3.5 临界时，二阶打平不等于能量不变

**例题 3.6（临界点的反例）。** 取 $R,\gamma>0$ 和 $L=2\pi R$，在 (3.2) 中选 $f(z)=\cos(z/R)$。命题 3.3 给出零二次系数。求这条精确保体积路径上第一个非零的能量变化项。

**解。** 写 $x=z/R$，用 $\langle\cdot\rangle_x$ 表示在 $[0,2\pi]$ 上的平均。此时 $r_\varepsilon'(z)=-\varepsilon\sin x$。在面积积分中，将 $x$ 平移 $\pi$，根号不变，乘在根号前的余弦项变号，所以这部分的平均为零。于是
$$
\frac{E[r_\varepsilon]}{E_0}
=\sqrt{1-\varepsilon^2/2}\,
  \left\langle\sqrt{1+\varepsilon^2\sin^2 x}\right\rangle_x.
$$
用 $\sqrt{1+y}=1+y/2-y^2/8+O(|y|^3)$，以及由 $\sin^2x=(1-\cos 2x)/2$ 算出的 $\langle\sin^2 x\rangle_x=1/2$、$\langle\sin^4 x\rangle_x=3/8$。因 $\sin^2 x\le1$，根号展开的余项对 $x$ 一致。相乘得到
$$
\begin{aligned}
\frac{E[r_\varepsilon]}{E_0}
&=\left(1-\frac{\varepsilon^2}{4}-\frac{\varepsilon^4}{32}+O(\varepsilon^6)\right)
  \left(1+\frac{\varepsilon^2}{4}-\frac{3\varepsilon^4}{64}+O(\varepsilon^6)\right)\\
&=1-\frac{9}{64}\varepsilon^4+O(\varepsilon^6).
\end{aligned}
$$
所以对充分小的非零 $\varepsilon$，能量实际上下降。二阶项为零，只是说二阶计算没有判出方向，并不是说沿这条形变能量不变。结合定理 3.5，$L<2\pi R$ 才是圆柱在这一类固定周期扰动下成为严格局部能量极小值的范围。

## 3.6 降能不告诉我们何时断开

能量比较给出的是一张形状清单：哪些邻近形状比圆柱所需的表面能更少。它没有规定液体怎样从细腰流到鼓包。即使额外知道某条形状历程 $r(t,\cdot)$ 的表面能一直下降，把它换成 $r(ct,\cdot)$，其中 $c>0$，仍会按相同次序经过相同的形状，走到同一形状的用时却变为原来的 $1/c$。这不是说两条历程都满足同一个流动方程，而是说单凭降能无法选出哪一个时钟。

要算小波的增长率，须给出流体的运动方程和界面条件。惯性关系到表面能可以怎样转成动能，黏性关系到运动怎样耗散。二次系数最负的波，不一定增长最快；即使知道初期增长率，也不能把小振幅展开一直用到细腰半径为零。第 2.3、2.4 节是在有重力、液面已静止的条件下，由墙边和远处的条件求形状。这里的周期接缝不要求液面趋平，$2\pi R$ 是单一波长的二阶能量分界，既不是前章的趋平距离，也不是液柱断裂的计时公式。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1　换一种保体积修正。** 取 $R,L,\gamma>0$，令 $k=2\pi/L$。对 $|\varepsilon|<1$，定义
$$
r_\varepsilon(z)=R\frac{1+\varepsilon\cos(kz)}{\sqrt{1+\varepsilon^2/2}}.
$$
验证它精确保体积，写出 $r_\varepsilon/R-1$ 到二阶的展开，并求相对能量变化的二次系数。把它与 (3.2) 中取 $f(z)=\cos(kz)$ 的保体积族比较：用同一个 $\varepsilon$ 时，半径函数相同吗？若允许换一个扰动参数，它们在圆柱附近经过的形状相同吗？

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2　长波里混入短波。** 取 $R,\gamma>0$、$L=4\pi R$，在 (3.2) 中取
$$
f(z)=\cos(2\pi z/L)+b\cos(6\pi z/L),\qquad b\in\mathbb R.
$$
求相对能量变化的二次系数，按 $b$ 判定它的正负和零点。一个扰动只要含有长于 $2\pi R$ 的波，就一定在小振幅下降能吗？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3　把两个短单元接起来。** 取 $R,\gamma>0$，令 $P=4\pi R/3$、$L=2P$。在体积固定为 $\pi R^2L$ 的长度 $L$ 周期单元中，先额外要求半径也是 $P$ 周期的。证明在这个限制下，一切充分小的非零扰动都使表面能上升。解除这个额外限制后，构造一个精确保体积、任意接近圆柱的降能形状。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4　同一个临界方向，两种能量结果。** 取 $R,\gamma>0$、$L=2\pi R$，写 $x=z/R$。对固定的 $b\in\mathbb R$ 和充分小的 $|\varepsilon|$，令
$$
r_\varepsilon=R\bigl(c_\varepsilon+\varepsilon\cos x+b\varepsilon^2\cos 2x\bigr),\qquad
c_\varepsilon=\sqrt{1-\varepsilon^2/2-b^2\varepsilon^4/2}.
$$
验证这族形状精确保体积，求 $C(b)$ 使
$$
\frac{E[r_\varepsilon]-E_0}{E_0}=C(b)\varepsilon^4+O(|\varepsilon|^5).
$$
给出 $C(b)$ 为正和为负的范围，并用它们说明同一个临界一阶方向可以有增能路径和降能路径。四阶系数为零时无须继续展开。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5　同一能量函数，不同的用时。** 设无量纲幅度为 $a$，给定能量函数 $F(a)=E_0-\kappa a^2/2$，其中 $\kappa>0$。给定 $m>0$，比较两条假想的演化律
$$
\dot a=-mF'(a),\qquad \dot a=-ma^2F'(a).
$$
两者都从 $a_0$ 出发，其中 $0<a_0<a_1<1$。验证在到达 $a_1$ 之前，能量都严格下降。分别求首次到达 $a_1$ 的用时，并比较固定 $a_1$ 时这两个用时随 $a_0\to0^+$ 的增长。

</div>
