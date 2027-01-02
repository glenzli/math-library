# 第四章　接触 Hamilton 场与辛化

Reeb 流保持接触形式的每个数值，这比只保持允许的切向方向更严格。例如，同时放大高度和斜率，可以把接触形式整体乘一个因子，而它的核没有变化。本章问：给定一个函数，怎样选出唯一的接触速度场？再附上一根正实数坐标，能不能让这类会缩放的流变成真正保辛的 Hamilton 流？

## 4.1 严格接触变换与一般接触变换

沿用第三章的接触流形 $(M^{2n+1},\alpha)$，记 $\xi=\ker\alpha$、$R=R_\alpha$。若微分同胚 $\phi$ 将 $\xi$ 送到自身且保持余定向，就称它为**接触微分同胚**。这等价于
$$
\phi^*\alpha=e^g\alpha
\tag{4.1}
$$
对某个光滑实函数 $g$ 成立：两个非零一形式有相同的核就逐点成比例，余定向保证比例为正，比例可用 $\phi^*\alpha(R)$ 读出，故是光滑函数。若还满足 $\phi^*\alpha=\alpha$，则称它**严格**保持接触形式。以下也把这些定义用于在开集间有定义的局部微分同胚。

**命题 4.1（接触流的无穷小条件）。** 向量场 $X$ 的局部流 $\phi_t$ 为接触微分同胚，当且仅当存在光滑函数 $h$ 使 $\mathcal L_X\alpha=h\alpha$。此时
$$
\phi_t^*\alpha=e^{g_t}\alpha,\qquad
g_t(p)=\int_0^t h(\phi_s(p))\,ds.
\tag{4.2}
$$
流严格保持 $\alpha$ 当且仅当 $h=0$。

**证明。** 若流保余定向与核，写 $\phi_t^*\alpha=f_t\alpha$，其中 $f_t=\phi_t^*\alpha(R)>0$，在 $(t,p)$ 上光滑且 $f_0=1$。对 $t=0$ 求导就得 $\mathcal L_X\alpha=h\alpha$。反过来，拉回随流的导数满足
$$
\frac{d}{dt}\phi_t^*\alpha=(h\circ\phi_t)\,\phi_t^*\alpha.
$$
对固定出发点，这是其余切空间中的标量线性方程，初值为 $\alpha$。解为 (4.2)，且比例恒正。当且仅当 $h=0$ 时，所有足够小的 $t$ 的比例恒为 $1$；必要性可在 $t=0$ 求导看出。

## 4.2 接触 Hamilton 向量场的构造

在固定 $\alpha$ 后，对光滑函数 $H:M\to\mathbb R$，想找出满足 $\alpha(X)=H$ 的接触向量场。符号 $R(H)=dH(R)$ 表示沿 Reeb 方向求导。

**定理 4.2（接触 Hamilton 场）。** 对每个 $H$，恰有一个接触向量场 $X_H$ 满足 $\alpha(X_H)=H$。它由
$$
\alpha(X_H)=H,\qquad
\iota_{X_H}d\alpha=R(H)\alpha-dH
\tag{4.3}
$$
确定，且
$$
\mathcal L_{X_H}\alpha=R(H)\alpha.
\tag{4.4}
$$

**证明。** 若 $X$ 是所求接触向量场，命题 4.1 和 Cartan 公式给
$$
h\alpha=\iota_Xd\alpha+dH.
$$
将 $R$ 代入，由 $d\alpha(X,R)=0$，得 $h=R(H)$。这就是 (4.3)。反过来，写 $X_H=H R+Y$，其中 $Y\in\xi$。把第二条限制到 $\xi$，得到 $d\alpha(Y,v)=-dH(v)$ 对所有 $v\in\xi$ 成立。第三章已证明这个限制非退化，故可唯一、光滑地解出 $Y$。第二条在 $R$ 上两边都为零，所以它确在整个切空间成立。再用 Cartan 公式得到 (4.4)，由命题 4.1 知确是接触向量场。

沿它的轨道，$H$ 不一定守恒。将 $X_H$ 代入 (4.3)，交替性给
$$
X_H(H)=H\,R(H).
\tag{4.5}
$$
因此若 $R(H)=0$，流严格保持 $\alpha$，也保持 $H$；没有这项条件时，$H$ 的变化率由它与 $R(H)$ 的乘积给出。

对接触体积 $\nu=\alpha\wedge(d\alpha)^n$，还有一个可直接检查的公式
$$
\mathcal L_{X_H}\nu=(n+1)R(H)\nu.
\tag{4.6}
$$
令 $h=R(H)$，在乘积法则中第一因子贡献 $h\nu$；每个 $d\alpha$ 因子求导给 $d(h\alpha)=dh\wedge\alpha+h\,d\alpha$。其中含 $dh\wedge\alpha$ 的项被最外面的 $\alpha$ 消去，所以余下恰为 $n h\nu$。这里用 Lie 导数与外微分交换，这可直接把流的拉回与外微分的交换式在时间零处求导得到。

**例题 4.3（高度函数的流）。** 对标准三维形式 $\alpha=dz-y\,dx$，求一般 $H$ 的速度，再取 $H=z$ 求流及其对 $\alpha$ 的作用。

**解。** 此时 $R=\partial_z$、$d\alpha=dx\wedge dy$，所以 (4.3) 的右端是 $-(H_x+yH_z)dx-H_y\,dy$。比较系数及 $\alpha(X_H)=H$，得到
$$
X_H=-H_y\,\partial_x+(H_x+yH_z)\,\partial_y+(H-yH_y)\,\partial_z.
\tag{4.7}
$$
当 $H=z$ 时，$X_H=y\,\partial_y+z\,\partial_z$，流为 $\phi_t(x,y,z)=(x,e^t y,e^t z)$，直接拉回可见 $\phi_t^*\alpha=e^t\alpha$。源点处 $H=z$，经过 $t$ 后成为 $e^t z$，这与 (4.5) 的 $R(H)=1$ 吻合。流保留接触平面，却在 $t\ne0$ 时不严格保持 $\alpha$。

## 4.3 接触 Hamilton 括号

两个接触向量场的 Lie 括号仍是接触向量场。确实，若 $\mathcal L_X\alpha=h\alpha$、$\mathcal L_Y\alpha=k\alpha$，则由 $\mathcal L_{[X,Y]}=\mathcal L_X\mathcal L_Y-\mathcal L_Y\mathcal L_X$，得
$$
\mathcal L_{[X,Y]}\alpha=(X(k)-Y(h))\alpha.
$$
结合定理 4.2，可把向量场括号翻译回函数，定义
$$
\{H,K\}_{\alpha}=\alpha([X_H,X_K])
=X_H(K)-K\,R(H).
\tag{4.8}
$$
最后一式由 $\mathcal L_{X_H}\alpha$ 的求值公式在 $X_K$ 上展开得到。定理 4.2 的双射 $H\mapsto X_H$ 是实线性的（两条确定方程对 $H$ 线性），且把 (4.8) 送到 Lie 括号。因此这个函数括号满足反对称性和 Jacobi 恒等式。它却不一定是对普通乘法的 Poisson 括号：$\{H,1\}_\alpha=-R(H)$，而任何对乘法的导子在常数 $1$ 上必为零。这里保留 $-K\,R(H)$，才能让函数括号准确反映接触向量场的括号。

## 4.4 辛化与 Hamilton 流的提升

在 $S=(0,\infty)\times M$ 上记第一坐标为 $r$，省略从第二因子拉回的记号，置
$$
\lambda=r\alpha,\qquad \omega=d\lambda=dr\wedge\alpha+r\,d\alpha.
\tag{4.9}
$$
这个辛流形称为以 $\alpha$ 表示的**辛化**。的确，$\omega$ 是恰当二形式，故闭；其最高次楔幂为
$$
\omega^{n+1}=(n+1)r^n\,dr\wedge\alpha\wedge(d\alpha)^n.
$$
没有 $dr$ 的项来自维数 $2n+1$ 的底面，故为零；至少两次取 $dr$ 的项也为零。剩下的式子处处非零，由命题 3.1 证明中的线性代数知 $\omega$ 非退化。若用另一正倍数形式 $f\alpha$，映射 $(r,p)\mapsto(r/f(p),p)$ 把后一辛化的典范一形式拉回为 $r\alpha$；所以尺度坐标会改，但带典范一形式的辛化自然对应。

**命题 4.4（接触微分同胚的辛化提升）。** 若 $\phi^*\alpha=e^g\alpha$，则覆盖 $\phi$ 且保持 $\lambda$ 的提升唯一，具体为
$$
\widetilde\phi(r,p)=\bigl(r e^{-g(p)},\phi(p)\bigr).
\tag{4.10}
$$
它尤其是辛微分同胚。

**证明。** 对 $r>0$，$r e^{-g(p)}$ 仍正；由 $\phi$ 的逆先恢复 $p$，再恢复尺度，所以 (4.10) 有光滑逆。直接拉回，
$$
\widetilde\phi^*(r\alpha)=r e^{-g}\phi^*\alpha=r\alpha.
$$
外微分给 $\widetilde\phi^*\omega=\omega$。若另一覆盖 $\phi$ 的映射保持 $\lambda$，可写作 $(r,p)\mapsto(c(r,p),\phi(p))$；对切向量 $(0,R_p)$ 求值，上述恒等式要求 $c(r,p)e^{g(p)}=r$，于是它与 (4.10) 相同。这里只说在覆盖给定 $\phi$ 且保持 $\lambda$ 的类里唯一，不断言任一保辛映射都有这种形式。

**定理 4.5（辛化后的 Hamilton 函数）。** 对接触 Hamilton 场 $X_H$，其流的提升由向量场
$$
\widetilde X_H=X_H-r\,R(H)\,\partial_r
\tag{4.11}
$$
生成。沿用《辛几何》第二章的约定 $\iota_{X_K^{\mathrm{symp}}}\omega=dK$，它是函数 $K(r,p)=-rH(p)$ 的辛 Hamilton 场。

**证明。** 把 (4.2) 及 $h=R(H)$ 代入 (4.10)。在 $t=0$ 对 $r e^{-g_t(p)}$ 求导得到 $-rR(H)(p)$，底面部分的导数是 $X_H$。这些提升满足局部流的复合律：由 (4.1) 应用两次拉回，$g_{t+s}=g_s+g_t\circ\phi_s$，而尺度恰相乘为 $r e^{-g_s-g_t\circ\phi_s}$。故 (4.11) 确是提升流的生成元。

在 $\omega=dr\wedge\alpha+r\,d\alpha$ 中收缩，利用 (4.3)，有
$$
\begin{aligned}
\iota_{\widetilde X_H}\omega
&=-rR(H)\,\alpha-H\,dr+r\bigl(R(H)\alpha-dH\bigr)\\
&=-H\,dr-r\,dH=-d(rH).
\end{aligned}
$$
所以在本书的辛符号约定下，函数应取 $-rH$；若采用 $\iota_{X_K^{\mathrm{symp}}}\omega=-dK$ 的约定，同一个场则标为 $rH$。这个负号只来自约定，不是两种流之间出现了矛盾。反过来，任何满足 $K(cr,p)=cK(r,p)$（$c>0$）的光滑函数都写成 $K=-rH$，其中 $H(p)=-K(1,p)$；同一个收缩计算和非退化性表明，它的辛 Hamilton 场正是相应接触场的提升。

式 (4.5) 还给出 $\widetilde X_H(rH)=-rR(H)H+rH R(H)=0$。因此接触流中的 $H$ 可以变化，但尺度补上恰好相反的变化，乘积 $rH$ 保持不变。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 在 $\alpha=dz-y\,dx$ 的三维标准模型中，求 $H=x$ 与 $K=y$ 的接触 Hamilton 场及其流。用 Lie 括号直接核对 $\{x,y\}_\alpha$，并另算 $\{z,1\}_\alpha$。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 在同一标准模型中考察 $\phi_t(x,y,z)=(e^t x,e^t y,e^{2t}z)$。求生成元的接触 Hamilton 函数、拉回因子、辛化提升，并用 (4.6) 与坐标雅可比行列式分别计算接触体积的变化，核对二者一致。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 对任一光滑函数 $p:\mathbb R\to\mathbb R$，令 $H(x,y,z)=p(y)$。求接触流；判断它在 $\mathbb R^3$ 上是否对所有时间存在、是否严格保持 $\alpha$。再写出辛化上的 Hamilton 函数和尺度随时间的变化。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 若 $\phi^*\alpha=e^g\alpha$，证明推前 $\phi_*X_H$ 的接触 Hamilton 函数是 $K=(e^g H)\circ\phi^{-1}$。对 $\phi(x,y,z)=(x,ay,az)$，$a>0$，与 $H=x$，分别从两边直接求出 $\phi_*X_H$，核对结果。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 在标准三维接触模型的辛化上令 $P=-ry$、$Q=r$，用 $(x,z,P,Q)$ 表示 $\lambda$ 与 $\omega$。当 $H=xz$ 时，用辛 Hamilton 方程解出这四个坐标的速度，再变回 $(r,x,y,z)$，和 (4.7)、(4.11) 的结果核对。无需积分求轨道。

</div>
