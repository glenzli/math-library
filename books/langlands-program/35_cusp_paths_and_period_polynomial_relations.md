# 第三十五章　把尖点之间的路径积分折成周期多项式

第十四章沿虚轴积分，得到尖点形式的完备 $L$ 函数。现在把虚轴看成从 $0$ 到 $\infty$ 的一条路径，并允许两端改为任意有理尖点。这样的积分不必逐条重新求：路径能拼接，换一个有理端点又等于给一个有限次多项式作坐标变换。我们首先证明极限与所取坐标无关，再用路径反向和一个三角形得到两条可逐项计算的关系。

## 35.1　怎样积分到有理尖点

令 $\Gamma=\mathrm{SL}_2(\mathbb Z)$，$f$ 是 $\Gamma$ 上偶权 $k\ge4$ 的尖点形式，记 $m=k-2$。设 $\mathscr C=\mathbb Q\cup\{\infty\}$，$\mathcal P_m$ 为复系数、次数至多 $m$ 的多项式空间。固定上半平面的一个点 $z_*$，对多项式变量 $X$ 定义
$$
J_f(z;X)=\int_{z_*}^z f(w)(w-X)^m\,dw.
$$
各系数的被积函数在上半平面全纯，且上半平面单连通，所以积分只依赖端点。对 $r\in\mathscr C$，选 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma$ 使得 $\gamma\infty=r$，以 $J_f(\gamma(iy);X)$ 在 $y\to\infty$ 的极限定义 $J_f(r;X)$。这样的一张坐标总能选到：若 $r=u/v$ 已约分，取第一列为 $(u,v)$，由 Bézout 等式补上行列式为一的第二列。

**命题 35.1（尖点端值）。** 上述极限按系数存在，不依赖使 $\gamma\infty=r$ 的矩阵。因而可以定义
$$
I_f(r,s;X)=J_f(s;X)-J_f(r;X)\qquad(r,s\in\mathscr C).
$$
它与 $z_*$ 无关，并满足 $I_f(r,s;X)+I_f(s,t;X)=I_f(r,t;X)$。

**证明。** 换元 $w=\gamma z$ 时，利用模变换律和导数 $dw=(cz+d)^{-2}dz$，有
$$
f(w)(w-X)^m\,dw
=f(z)\big((a-cX)z+(b-dX)\big)^m\,dz .
\tag{35.1}
$$
关键的幂次数恰好相消，因为 $k-m-2=0$。尖点条件给 $f(x+iy)=O(e^{-2\pi y})$，大 $y$ 时在 $x$ 上一致：令 $q=e^{2\pi i z}$，则 $f(z)/q$ 在 $q=0$ 附近有界。式 (35.1) 在竖直射线上逐系数被指数衰减乘次数至多 $m$ 的多项式控制，故有极限。若 $\gamma'$ 也把 $\infty$ 送到 $r$，则 $\gamma^{-1}\gamma'$ 固定 $\infty$，必为 $\pm T^n$，其中 $Tz=z+1$。比较 $iy$ 与 $n+iy$，二者之间水平线段上的积分逐系数被 $O((1+y)^m e^{-2\pi y})$ 控制，趋于零；式 (35.1) 因而给同一个极限。更换基点只给所有 $J_f$ 同加一个多项式，取差后消去。最后的拼接公式是端点差的相消。$\square$

## 35.2　哪一边的矩阵应该取逆

对于 $\gamma$ 如上，规定 $\mathcal P_m$ 上的右作用
$$
(P|\gamma)(X)=(cX+d)^mP\left(\frac{aX+b}{cX+d}\right).
$$
右边按多项式展开，即使 $cX+d=0$ 也取展开后的值。用二元齐次式 $Y^mP(X/Y)$ 看，这就是在列向量 $(X,Y)$ 上代入矩阵 $\gamma$，所以 $(P|\gamma)|\delta=P|(\gamma\delta)$。因 $m$ 为偶数，$-I$ 的作用是恒等。

**命题 35.2（换元与路径余循环）。** 尖点积分满足
$$
I_f(\gamma r,\gamma s;\,\cdot)\,|\gamma=I_f(r,s;\,\cdot).
\tag{35.2}
$$
特别地，若定义 $C_f(\gamma)=I_f(\gamma^{-1}\infty,\infty;\,\cdot)$，则
$$
C_f(\gamma\delta)=C_f(\gamma)|\delta+C_f(\delta).
\tag{35.3}
$$

**证明。** 先在两个上半平面点之间做换元 $w=\gamma z$，并在目标积分中把 $X$ 换成 $\gamma X$。恒等式
$$
\gamma z-\gamma X=\frac{z-X}{(cz+d)(cX+d)}
$$
与 $k-m-2=0$ 一起表明，乘上 $(cX+d)^m$ 后被积式回到 $f(z)(z-X)^m\,dz$；先排除分母为零的一点，再用多项式恒等延拓到那一点。沿定义尖点极限的射线取极限即得 (35.2)。对 (35.3)，在从 $\delta^{-1}\gamma^{-1}\infty$ 到 $\infty$ 的路径中插入 $\delta^{-1}\infty$。第一段按 (35.2) 是 $C_f(\gamma)|\delta$，第二段正是 $C_f(\delta)$。$\square$

例如记 $r_f=I_f(0,\infty;\,\cdot)$，则 $I_f(1,\infty;\,\cdot)=r_f|T^{-1}=r_f(X-1)$，所以 $I_f(0,1;\,\cdot)=r_f(X)-r_f(X-1)$。这里的逆不是符号习惯随意改动：$T$ 把原端点 $0,\infty$ 变成 $1,\infty$，而把积分值从原坐标送回新坐标应当作用 $T^{-1}$。

## 35.3　反向和三角形各给一条关系

取
$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad
R=TS=\begin{pmatrix}1&-1\\1&0\end{pmatrix}.
$$

**定理 35.3（周期多项式的两条 Manin 关系）。** 对周期多项式 $r_f$，
$$
r_f+r_f|S=0,\qquad r_f+r_f|R+r_f|R^2=0.
\tag{35.4}
$$

**证明。** $S$ 交换 $0,\infty$，故 (35.2) 表明 $r_f|S$ 是反向积分 $I_f(\infty,0;\,\cdot)$。矩阵 $R$ 在尖点上按 $\infty\mapsto1\mapsto0\mapsto\infty$ 循环。由 (35.2)，$r_f|R=I_f(1,0;\,\cdot)$，$r_f|R^2=I_f(\infty,1;\,\cdot)$。三段用命题 35.1 相加恰为零。$\square$

实际上所有有理尖点路径的积分都可写成 $r_f$ 的若干变换之和。只需考虑 $I_f(r,\infty;\,\cdot)$，一般两端可对这种积分取差。若 $r=u/v$ 已约分且 $v>1$，选 $1\le d<v$ 使 $ud\equiv1\pmod v$，令 $b=(ud-1)/v$。矩阵 $\gamma=\begin{pmatrix}u&b\\v&d\end{pmatrix}$ 给从 $b/d$ 到 $u/v$ 的相邻一段 $r_f|\gamma^{-1}$，然后继续处理分母更小的 $b/d$。最后剩一个整数到 $\infty$，由平移计算。路径反向时要减去这一段。这就是有限化的原因，不要求每条路径的积分都另作求积。

式 (35.4) 给尖点形式的周期多项式必须满足的条件，但并不单靠它们证明每个形式解都来自尖点形式。练习 35.5 已给一个不能倒推的权四例子。一般模符号与积分配对可对照 [William Stein, *Modular Forms: A Computational Approach*, General Modular Symbols](https://wstein.org/books/modform/modform/modular_symbols.html)；这里仅使用上面构造出的积分和关系，不调用一般表示定理。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 取 $m=4$、$P=X^2$。分别计算 $P|S$、$P|R$ 和 $P|R^2$，并直接算一次 $(P|R)|R$ 核对右作用的顺序。遇到 $X=0$ 或 $X=1$ 时如何取值？

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 为尖点 $1/2$ 选 $\gamma=\begin{pmatrix}1&0\\2&1\end{pmatrix}$。将 $J_f(\gamma(iy);X)$ 的尾部积分搬回 $\infty$，并计算在 $X=1/2$ 时的被积函数。用高度 $y$ 的水平线段直接解释，为什么换 $\gamma T^3$ 不改变端值。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 先证明 $C_f(T^n)=0$ 对所有整数 $n$ 成立，再用余循环公式求 $C_f(T^{-3}ST^2)$ 和 $C_f(ST^2S)$。核对第一个答案的平移方向。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 把从 $0$ 到 $2/3$ 的路径经 $1/2$ 分成两段。为每段找出将 $(0,\infty)$ 送到其端点的矩阵，写成两个 $r_f$ 变换之和，明确作用方用的逆矩阵。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 取 $m=2$。求满足两条 Manin 关系的全部多项式，再用第十八章的 $S_4=0$ 解释为什么这些关系不是周期多项式来自尖点形式的充分条件。

</div>
