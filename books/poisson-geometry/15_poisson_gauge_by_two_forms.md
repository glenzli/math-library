# 第十五章　给叶上的辛形式加一项，什么时候还能取逆

同一层叶上的面积形式加倍以后，可产生的速度方向可能一点没少，但同一个函数引起的速度会变慢。若把原来的面积形式恰好抵消，继续用分母公式就会遇到零；此时究竟是几何对象没了，还是只有它的 Poisson 写法失效？上一章留下的向量和一形式的配对恰好能区分这两件事。本章先给配对中的一形式做一个线性修改，再分别检查它能不能仍写成 Poisson 图、以及新的括号能不能满足 Jacobi。

## 15.1 把二形式加到每一对允许量里

令 $B$ 是 $M$ 上的光滑二形式。用 $B^\flat X=\iota_X B$ 记其收缩，并按[第十四章](14_dirac_graphs_and_leafwise_forms.md)的负收缩约定定义
$$
e^B(X,\alpha)=(X,\alpha-B^\flat X).
\tag{15.1}
$$
这个映射不改切分量，逆是 $e^{-B}$，而且 $e^C e^B=e^{B+C}$。它保持 (14.1) 的配对，因为额外项 $-B(X,Y)-B(Y,X)$ 抵消；所以即使 $B$ 不闭，它也把一个极大各向同性子丛送成同样类型的子丛。有些文献以正号写 (15.1)，那里的参数相当于本章的 $-B$。例子与进一步结果可参见 [Bursztyn 和 Radko](https://www.numdam.org/item/AIF_2003__53_1_309_0/)。

**命题 15.1（改变括号的项恰是 $dB$）。** 若 $a=(X,\alpha)$、$b=(Y,\beta)$，则
$$
[e^Ba,e^Bb]_{\rm D}
=e^B[a,b]_{\rm D}-(0,\iota_Y\iota_XdB).
\tag{15.2}
$$
若 $L$ 是 Dirac 结构，则 $e^BL$ 仍是 Dirac 结构当且仅当在每个点
$$
dB(X,Y,Z)=0\qquad\text{对一切 }X,Y,Z\in\operatorname{pr}_{TM}L.
\tag{15.3}
$$
这里不要求切投影的秩恒定。因而 $dB=0$ 总是充分条件，但并非必要。

**证明。** 代入 (14.2)，一形式分量新出现的项是 $-\mathcal L_X\iota_Y B+\iota_Yd\iota_X B$。与 (14.4) 同样，把 Lie 导数与收缩交换，再用 Cartan 公式，得到 $-\iota_{[X,Y]}B-\iota_Y\iota_XdB$，其中第一项已在 $e^B[a,b]_{\rm D}$ 内。由原 $L$ 的封闭性，(15.2) 右端第一项属于 $e^BL$；故只需第二项也属于它。给定一点，$e^BL$ 的纯余切部分恰是其切投影的零化子，理由是配对正交补等于自身，这一点不依赖投影常秩。切投影又与 $L$ 的相同，所以条件就是 $\iota_Y\iota_XdB$ 在所有这些 $Z$ 上取零。任一 $L$ 纤维元素能延到局部光滑截面；逐点选择三个原像即得完整的 (15.3)。

在常秩区，(15.1) 直接把 $\alpha|_F=-\iota_X\omega_F$ 变成 $(\alpha-\iota_X B)|_F=-\iota_X(\omega_F+B|_F)$。这时 (15.3) 就是在每张叶上 $B$ 的限制是闭的，和命题 14.2 相符。

## 15.2 能否重新以一形式作输入

设原来是 Poisson 图 $L_\pi=\{(\rho\alpha,\alpha)\}$，其中 $\beta(\rho\alpha)=\pi(\alpha,\beta)$。对每一点记余切空间上的线性算子
$$
G_B=I-B^\flat\rho:T^*M\longrightarrow T^*M.
$$

**定理 15.2（Poisson 规范变换）。** 在 $G_B$ 可逆的点组成的开集上，$e^B L_\pi$ 是双向量的图，其锚为
$$
\rho_B=\rho G_B^{-1}.
\tag{15.4}
$$
在这里 $\rho_B$ 定义 Poisson 括号当且仅当 (15.3) 沿 $F=\operatorname{im}\rho$ 成立。若 $G_B$ 在某点不可逆，则变换后的子空间在该点不能写成任何从余切到切空间的图；其作为极大各向同性子空间仍然存在。

**证明。** 变换后的元素全写成 $(\rho\alpha,G_B\alpha)$，且 $\alpha\mapsto(\rho\alpha,G_B\alpha)$ 单射，因为它是原图参数化接一个可逆映射。若 $G_B$ 可逆，对第二分量作参数替换，即得 (15.4)。由于变换后仍各向同性，新的锚必是反对称的，从而对应一个光滑双向量。反之若 $G_B$ 不可逆，取非零 $\alpha$ 在其核内，则 $\rho\alpha\ne0$（否则 $G_B\alpha=\alpha$）。所以变换后的子空间含有非零纯切向量，不能通过余切投影一一参数化。最后用命题 15.1 与命题 14.1 的图判据，将 Dorfman 封闭性等价地化为 Jacobi 恒等式。

在 $G_B$ 可逆处，$\operatorname{im}\rho_B=\operatorname{im}\rho$；而两者的核同为这个像的零化子，因为二者都反对称。由此局部 Casimir 不变，且正则区的叶不变，叶向辛形式改为 $\omega_F+B|_F$。若新叶向形式在某点有核，式 (14.5) 说明这一核正是变换图的纯切部分，解释了分母失效的几何含义。特别地，常秩为二时 (15.3) 自动满足，因为三形式在二维方向上的限制总为零；但这并不保证 $G_B$ 可逆。

**例 15.3（闭形式可让图停止以余切为输入）。** 在 $\mathbb R^2$ 取 $\{x,y\}=1$，于是叶向形式是 $\omega=dx\wedge dy$。取 $B=-\omega$，则新的一形式分量全部为零，变换图为 $\{(X,0)\}$。它仍是 Dirac 结构，因为向量场的 Lie 括号仍是向量场；它既不是原括号，也不是零括号的图，后者是 $\{(0,\alpha)\}$。这里坏掉的是“给定任意余切输入就能唯一求速度”，而非封闭性。

## 15.3 可加到叶上的项，不一定能被坐标变换删掉

**命题 15.4（一个全局可消去的情形）。** 设 $M$ 紧且无边界，原 Poisson 结构正则，$B=d\eta$ 为恰当二形式。若对全部 $\tau\in[0,1]$，$I-\tau B^\flat\rho$ 处处可逆，则存在保叶的微分同胚 $\varphi_1$，把原括号送到由 $B$ 变换后的括号。

**证明。** 在同一个叶分布 $F$ 上记 $\omega_{F,\tau}=\omega_F+\tau B|_F$。由可逆条件，这些叶向形式都非退化。设 $\rho_\tau$ 是 (15.4) 对 $\tau B$ 的锚，令 $V_\tau=\rho_\tau\eta$，于是 $\iota_{V_\tau}\omega_{F,\tau}=-\eta|_F$。紧性使光滑含时场在这段有限时间上有全局流 $\varphi_\tau$；场切于 $F$，所以正向、反向流都留在同一叶上。逐叶用含时拉回公式和 Cartan 公式，可得
$$
\frac{d}{d\tau}\varphi_\tau^*\omega_{F,\tau}
=\varphi_\tau^*\bigl(B|_F+d_F\iota_{V_\tau}\omega_{F,\tau}\bigr)=0 .
$$
因此 $\varphi_1^*\omega_{F,1}=\omega_F$。保叶地图在每叶上拉回辛形式，求逆后就把原锚推成新锚；两个括号只利用叶向微分，故是所需 Poisson 微分同胚。

这个全局条件不能仅换成 $B$ 闭。以 $T^2=\mathbb R^2/\mathbb Z^2$ 的 $\omega=dx\wedge dy$ 为例，取闭形式 $B=\omega$。整个路径的叶向形式是 $(1+\tau)\omega$，一直非退化，但端点的辛面积分别是一和二。任何把它们联系起来的 Poisson 微分同胚都须保持辛面积，矛盾。换坐标与在不改叶分布的条件下替换叶向形式，是不同的操作。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在 $\{q,p\}=1$ 的标准平面取 $B=b\,dq\wedge dp$，其中 $b\in\mathbb R$ 为常数。直接算 $G_B$，给出所有 $b$ 的变换子空间，在可逆时写出新括号。$b=-1$ 时它和零括号有何区别？

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 在 $\mathbb R^3$ 取 $\pi=z\,\partial_x\wedge\partial_y$ 与 $B=h(z)\,dx\wedge dy$。求可逆区域及变换后的 $\pi_B$，并分别考察 $h(z)=z$ 与 $h(z)=1$。第一个 $B$ 在环境中不闭，为什么变换后仍是 Poisson 结构？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 在 $\{x,y\}=1$、$z$ 为 Casimir 的 $\mathbb R^3$ 上取 $B=dx\wedge dz$。对一般一形式计算 $B^\flat\rho$ 与 $G_B^{-1}$，证明新括号和原括号相同，虽然 $B^\flat\rho$ 并不为零。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 在标准四维辛空间取 $B=q_1\,dq_2\wedge dp_2$。在 $q_1>-1$ 的开集写下新的两对坐标括号，并用一组坐标明确算出非零 Jacobiator。指出失败的是哪条条件，而不是把它误认为 $G_B$ 不可逆。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 在单位二维环面取 $B=\varepsilon\cos(2\pi x)\,dx\wedge dy$、$|\varepsilon|<1$。给出一个全局一形式原像，验证规范路径处处可逆；不解含时方程，直接构造一个把 $\omega$ 拉回成 $\omega+B$ 的微分同胚，说明其方向与命题 15.4 的 $\varphi_1$ 有何不同。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
