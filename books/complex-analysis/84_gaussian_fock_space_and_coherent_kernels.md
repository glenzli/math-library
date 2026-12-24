# 第八十四章　Gauss 权下的 Fock 空间与相干核

在有界区域的 Bergman 空间里，区域边界限制了积分。若把区域扩大到整张复平面，同时用 Gauss 权压住无穷远，所有多项式仍有有限范数。由此得到的 Hilbert 空间既保留整函数的解析结构，又能用一个显式的核做点值、平移和局部平均。比如，在原点读数的极值函数是常数，到了远处却是一支有方向的指数。这个变化正好量出在 Gauss 权下移动评价位置的代价。

## 84.1 从圆周正交读出系数范数

设 $\alpha>0$，定义

$$
\mathcal F_\alpha^2=
\left\{F\text{ 在 }\mathbb C\text{ 上全纯}:
\|F\|_\alpha^2=\frac{\alpha}{\pi}\int_\mathbb C |F(z)|^2e^{-\alpha|z|^2}dA(z)<\infty\right\}.
$$

内积在第一个变量上线性。若 $F(z)=\sum_{n\ge0}a_n z^n$，圆上的幂函数正交给出径向积分恒等式

$$
\|F\|_\alpha^2
=2\alpha\sum_{n=0}^\infty |a_n|^2\int_0^\infty r^{2n+1}e^{-\alpha r^2}\,dr
=\sum_{n=0}^\infty |a_n|^2\,\frac{n!}{\alpha^n}.
$$

每个固定圆上级数一致收敛，角向平均可以先取有限和后取极限；径向交换用非负级数的单调收敛。令 $s=\alpha r^2$，并分部积分处理 $\int_0^\infty s^n e^{-s}\,ds=n!$，得到最后一个系数。

反过来，每个平方可和的序列 $(c_n)$ 都给一个整函数

$$
F(z)=\sum_{n=0}^\infty c_n e_n(z),
\qquad e_n(z)=\frac{\alpha^{n/2}z^n}{\sqrt{n!}}.
$$

Cauchy–Schwarz 及 $\sum|e_n(z)|^2=e^{\alpha|z|^2}$ 保证局部一致收敛。前式证明这个对应是 $\ell^2$ 到 $\mathcal F_\alpha^2$ 的满等距，因此空间完备，$(e_n)$ 为正交归一基。这一步也说明 $\alpha$ 不是装饰：它决定同一单项式在什么尺度上归一化。

## 84.2 再生核给出准确的点值代价

对 $w\in\mathbb C$，点值泛函的表示元是

$$
K_w(z)=\sum_{n=0}^\infty \overline{e_n(w)}e_n(z)=e^{\alpha z\overline w}.
$$

由系数内积得 $F(w)=\langle F,K_w\rangle_\alpha$，而 $\|K_w\|_\alpha^2=K_w(w)=e^{\alpha|w|^2}$，所以

$$
|F(w)|\le e^{\alpha|w|^2/2}\|F\|_\alpha.
$$

非零函数取等当且仅当是 $K_w$ 的倍数。这既是增长上界，也是精确最优的评价范数。不能把这个对每个 $w$ 分别实现的最优行为理解成某个固定的单位函数能在所有点都取等：不同 $w$ 的核一般不共线。

把 $K_w$ 归一化为 $k_w=e^{-\alpha|w|^2/2}K_w$，则

$$
\langle k_w,k_v\rangle_\alpha=
e^{\alpha v\overline w-\alpha(|v|^2+|w|^2)/2},\qquad
|\langle k_w,k_v\rangle_\alpha|
=e^{-\alpha|v-w|^2/2}.
$$

评价位置拉开时，归一化评价向量的重叠呈 Gauss 衰减。再生公式也给一个完全由面积积分表达的恒等式：

$$
\frac{\alpha}{\pi}\int_\mathbb C
|\langle F,k_w\rangle_\alpha|^2\,dA(w)=\|F\|_\alpha^2.
$$

它不要求挑一个离散正交基；核的连续族已经以这条等式恢复范数。

## 84.3 平移必须补偿权重

通常的 $F(z-w)$ 改变积分中的 Gauss 权。定义

$$
(T_wF)(z)=e^{\alpha z\overline w-\alpha|w|^2/2}F(z-w).
$$

计算模的平方与权的乘积：

$$
|T_wF(z)|^2 e^{-\alpha|z|^2}=|F(z-w)|^2 e^{-\alpha|z-w|^2}.
$$

因此 $T_w$ 保范，且 $T_{-w}$ 为逆，所以是酉算子。它把常数函数 $1$ 送到 $k_w$。两个平移复合则满足

$$
T_uT_v=e^{-i\alpha\operatorname{Im}(u\overline v)}\,T_{u+v}.
$$

乘子的模为一，但如果在黑板上只写 $T_uT_v=T_{u+v}$，就会丢掉先后次序的相位。直接相乘时多出的指数是 $-\alpha u\overline v+\alpha\operatorname{Re}(u\overline v)$，完全来自第二个补偿因子在 $z-u$ 而不是 $z$ 处取值。

## 84.4 与另外两个全纯空间的区别

在单位圆盘上的 Hardy 空间中，系数范数不带阶乘；单位圆 Bergman 空间的系数范数则有 $1/(n+1)$。这里的 $n!/\alpha^n$ 来自对整个径向半轴积分，而不是边界或固定圆盘；写成归一基时，核因此变成指数。下一章把这些单项式与实轴上同样具有 Gauss 权的 Hermite 基一一对应。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

在 $\mathcal F_\alpha^2$ 中算出 $\|z^n\|_\alpha^2$ 与 $\langle z^n,z^m\rangle_\alpha$。说明 $F\mapsto F(\cdot/\sqrt\alpha)$ 是从 $\mathcal F_\alpha^2$ 到 $\mathcal F_1^2$ 的酉同构。

</div>

<div data-mb-exercise="ch84-ex02">

对 $a\in\mathbb C$ 求 $F(z)=e^{az}$ 的范数平方；写出找哪个点 $w$ 可把 $F$ 看作再生核 $K_w$。

</div>

<div data-mb-exercise="ch84-ex03">

求泛函 $F\mapsto F'(0)$ 的范数并确定所有非零取等函数。再对任意 $w$ 写出一个表示 $F'(w)$ 的向量，并求它的范数平方。

</div>

<div data-mb-exercise="ch84-ex04">

令 $u=a$、$v=ib$，其中 $a,b$ 为实数。求交换 $T_u,T_v$ 顺序所带来的相位。指出相位等于一的一类非零例子。

</div>

<div data-mb-exercise="ch84-ex05">

假设 $F\in\mathcal F_\alpha^2$ 与所有 $k_w$ 正交，证明 $F=0$。若仅知道与实轴上的 $k_w$ 全部正交，结论是否改变？给出理由。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
