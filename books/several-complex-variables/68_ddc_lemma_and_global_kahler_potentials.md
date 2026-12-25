# 第六十八章　ddᶜ 引理：什么时候局部的势能拼成全局势

局部闭的实 $(1,1)$ 形式有势，这是只在一张坐标图里说的话。全局上并非总能拼起来：例如 $\omega$ 若是 $i\partial\bar\partial$ 的像，它的最高次体积积分就不会为正。紧致 Kähler 流形上，有一个精确的补救条件：去掉形式的 de Rham 类后，局部势的障碍都消失。这不是重新逐图做一次拼接，而是用调和投影和一个交叉伴随恒等式直接造出全局原形式。

## 68.1　固定符号，先去掉调和部分

令 $Y$ 为紧致无边界 Kähler 流形。在全局复值形式上定义
$$
             d^c=i(\bar\partial-\partial),\qquad dd^c=2i\partial\bar\partial.
\tag{68.1}
$$
这里 $i$ 为虚数单位。因共轭同时交换 $\partial,\bar\partial$ 并改变 $i$ 的符号，$d^c$ 保持实形式。由双复形关系有 $(d^c)^2=0$、$d^c d=-d d^c$。同时 $d\alpha=d^c\alpha=0$ 等价于 $\partial\alpha=\bar\partial\alpha=0$，不要求 $\alpha$ 先是纯型。

使用[第六十六章](66_hodge_decomposition_and_harmonic_representatives.md)的调和投影和 Green 算子。因 $\Delta_{\bar\partial}=\tfrac12\Delta_d$，令 $G_{\bar\partial}=2G_d$，则
$$
                         \Delta_{\bar\partial}G_{\bar\partial}\alpha
                               =\alpha-\mathsf H\alpha .
\tag{68.2}
$$
这里 $\mathsf H$ 是该总次数的调和投影。算子 $\partial,\bar\partial$ 都与 $\Delta_{\bar\partial}$ 交换：对 $\bar\partial$ 直接由 $\bar\partial^2=0$ 展开，对 $\partial$ 则先用 $\Delta_{\bar\partial}=\Delta_\partial$。若 $\alpha$ 同时为 $\partial,\bar\partial$ 闭，$u=G_{\bar\partial}\alpha$ 也同时闭。例如 $\Delta_{\bar\partial}(\partial u)=0$，因为等式 (68.2) 的右侧在 $\partial$ 下为零（调和形式也 $\partial$-闭）。而 $\partial u$ 属于 $\partial$ 的像，与调和空间正交，因为调和形式满足 $\partial^*=0$。因此 $\partial u=0$；$\bar\partial u$ 同理。

## 68.2　用一个交叉恒等式写出二阶原形式

设 $\alpha$ 同时为 $\partial,\bar\partial$ 闭且 $\mathsf H\alpha=0$。用上一步的 $u=G_{\bar\partial}\alpha$，(68.2) 给
$\alpha=\Delta_{\bar\partial}u=\bar\partial\bar\partial^*u$，因为 $\bar\partial u=0$。由[第六十五章](65_kahler_identities_and_laplacians.md)的 $\bar\partial^*=-i[\Lambda,\partial]$ 和 $\partial u=0$，
$$
                   \alpha=\bar\partial (i\partial\Lambda u)
                           =-i\partial\bar\partial\Lambda u
                           =dd^c\big(-\tfrac12\Lambda u\big).
\tag{68.3}
$$
若 $\alpha$ 有纯型 $(p,q)$，$G_{\bar\partial}$ 保持类型，因为算子与类型投影交换且在调和正交补的逆唯一，故给出的 $\partial\bar\partial$ 原形式就是 $-i\Lambda u$，其型为 $(p-1,q-1)$。当 $p=0$ 或 $q=0$，$\Lambda u=0$，这个情形结论是 $\alpha=0$。反过来，$dd^c$ 的任一像同时 $d,d^c$ 闭且 $d$-恰当，因而自动与调和空间正交。

**定理 68.1（紧致 Kähler 流形的 $dd^c$ 引理）。** 对全局光滑复值形式，逐总次数有
$$
                  \operatorname{im}d\cap\ker d^c
                     =\operatorname{im}(dd^c)
                     =\ker d\cap\operatorname{im}d^c .
\tag{68.4}
$$
若形式为实，可取实的 $dd^c$ 原形式。等价地，对同时为 $\partial,\bar\partial$ 闭的纯型形式，只要在 $d,\partial,\bar\partial$ 中任一个是恰当的，它就是同型意义下的 $\partial\bar\partial$ 像。

**证明。** (68.4) 两端的候选都同时 $d,d^c$ 闭，故 $\partial,\bar\partial$ 闭。任一 $d$-恰当形式正交于调和空间，因为 $d^*$ 杀调和形式；任一 $d^c$-恰当形式也正交，因为 $\partial^*,\bar\partial^*$ 都杀同一组调和形式。故 (68.3) 给从两端到中间的包含。反向只用 (68.1) 的平方为零和反交换关系。取实部可保持等式，因为 $dd^c$ 是实算子。纯型版本中 $\partial$-或 $\bar\partial$-恰当同样正交于调和空间，遂由 (68.3)；任一 $\partial\bar\partial$ 像反过来是这三者各自的像，例如 $d(\bar\partial\beta)=\partial\bar\partial\beta$。

## 68.3　什么情况下两份 Kähler 形式有同一个势差

若 $\omega_0,\omega_1$ 是 $Y$ 上两份实 Kähler 形式，且 de Rham 类相同，则差 $\alpha=\omega_1-\omega_0$ 是 $d$-恰当的实闭 $(1,1)$ 形式。闭性和类型使它分别 $\partial,\bar\partial$ 闭，故 (68.4) 给实光滑函数 $v$ 使 $\alpha=dd^c v$。因此总可写
$$
                     \omega_1=\omega_0+i\partial\bar\partial\phi,
                     \qquad \phi=2v\ \text{为全局实函数}.
\tag{68.5}
$$
反之，若右边仍正定，它与 $\omega_0$ 同类，因为修正项为外微分。若 $Y$ 连通，$\phi$ 只差一个常数：差函数在小图上是全纯函数的实部，在紧空间取最大值处用局部最大值原理得在该点邻域恒定；最大值集合因此既闭又开，迫使全局恒定。注意 (68.5) 只是同一个类里两个度量之间的写法，并不声称任取一份体积形式就能找到合适的 $\phi$。

## 习题

<div data-mb-exercise="ch68-ex01">

**练习 68.1。** 在一维平面坐标 $z=x+i y$ 下，对实光滑函数 $f$ 计算 $d^c f$ 和 $dd^c f$，并用 $f=|z|^2$ 核对 (68.1) 的符号与因子。

</div>

<div data-mb-exercise="ch68-ex02">

**练习 68.2。** 设 $\alpha$ 是紧致 Kähler 流形上 $d$-闭的 $(0,q)$ 形式。若 $\alpha$ 为 $\bar\partial$-恰当，证明它在形式层面已经为零，而不是仅仅在上同调中为零。

</div>

<div data-mb-exercise="ch68-ex03">

**练习 68.3。** 设 $\omega_0,\omega_1$ 为同一个 de Rham 类中的 Kähler 形式，且 $\omega_1=\omega_0+i\partial\bar\partial\phi$。证明 $\omega_t=\omega_0+t\,i\partial\bar\partial\phi$ 对 $0\le t\le1$ 始终 Kähler，且同类。该论证能保证 $t>1$ 吗？

</div>

<div data-mb-exercise="ch68-ex04">

**练习 68.4。** 设 $C$ 是紧致连通复曲线，$\omega$ 为 Kähler 形式，$f$ 为实光滑函数。证明方程 $dd^c u=f\omega$ 有全局实光滑解，当且仅当 $\int_C f\omega=0$；用标量 Green 算子写出一个解。

</div>

<div data-mb-exercise="ch68-ex05">

**练习 68.5。** 若紧致 Kähler 流形上两份同为 $(p,q)$ 型的 $d$-闭形式表示同一个 de Rham 类，证明它们也表示同一个 Dolbeault 类。若 $p=0$ 或 $q=0$，说明为何结论更强。

</div>

[本章习题解答](SOLUTIONS.md#第六十八章)
