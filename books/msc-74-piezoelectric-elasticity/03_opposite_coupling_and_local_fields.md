# 第三章　相反耦合系数与层内电场

若一层受拉时倾向于产生向右的电位移，另一层的耦合符号相反，则把两层的电势降相加时可能发生抵消。端点上看到的结果可以像一个完全无耦合的线性体，然而每层的电场和应变仍须分别服从它自己的本构关系。

本章给出抵消的充要条件，构造端点短路时一正一负的内部电场，再与一个具有完全相同端点关系的均匀无耦合模型比较。经过这些计算，就能分清端点条件限制了哪些量，以及哪些局部分布不能从端点数据恢复。

## 3.1 抵消条件与可辨识性

第二章的端点式给
$$
\left.\frac{\partial \Delta u}{\partial D}\right|_T=\mathcal B,\qquad
\left.\frac{\partial V}{\partial T}\right|_D=-\mathcal B,\qquad
\mathcal B=\frac{\ell_1 e_1}{c_1\kappa_1+e_1^2}
          +\frac{\ell_2 e_2}{c_2\kappa_2+e_2^2}.
$$
所以整体的双向耦合恰在 $\mathcal B=0$ 时消失。对非零的 $e_1,e_2$，抵消要求符号相反，且按长度与分母加权后的大小相等。仅知道两个符号相反，仍不能推出数值抵消。

**命题 3.1（端点相同的均匀模型）。** 若 $\mathcal B=0$，则在全部四种边界搭配下，双层结构的端点关系与一个长度为 $L$、参数
$$
e_{\mathrm{eff}}=0,\qquad
c_{\mathrm{eff}}=L/\mathcal A,\qquad
\kappa_{\mathrm{eff}}=L/\mathcal C
$$
的均匀模型完全一致。

**证明。** 当 $\mathcal B=0$，端点关系是 $\Delta u=\mathcal A T$、$V=\mathcal C D$。无耦合均匀体有 $T=c_{\mathrm{eff}}\varepsilon$、$D=\kappa_{\mathrm{eff}}E$，且常系数下 $\Delta u=L\varepsilon$、$V=LE$，所以给出完全相同的两式。第二章已证明各种搭配的求解唯一，因此即使改变已知量，端点结果仍相同。$\square$

这个结论只涉及端点映射。分层时的 $u,\varphi$ 由每层的局部关系积分得到，均匀模型则给单一直线，内部状态可以不同。

## 3.2 两层相反电场的精确例子

取 $\ell_1=\ell_2=1$，且 $c_1=c_2=2$、$\kappa_1=\kappa_2=1$，但 $e_1=1,e_2=-1$。此时
$$
P_1=P_2=3,\qquad
\mathcal A=\tfrac23,\qquad \mathcal B=0,\qquad \mathcal C=\tfrac43.
$$
给定总伸长 $\Delta u=2$ 且端点短路 $V=0$。端点关系给 $T=3,D=0$，层内场为
$$
\varepsilon_1=\varepsilon_2=1,\qquad E_1=-1,\quad E_2=1 .
$$
若取 $u(0)=\varphi(0)=0$，则 $u(x)=x$，而
$$
\varphi(x)=
\begin{cases}
x, & 0\le x\le 1,\\
2-x, & 1\le x\le 2.
\end{cases}
$$
界面电势是 $1$，两个端点电势均为零。每层 $D=e_i\varepsilon_i+\kappa_iE_i=0$，无须用自由面电荷来解释电场跳变。两个层内能量密度均为 $3/2$，而总内能为 $3$，与 $\tfrac12(T\Delta u+DV)$ 一致。

命题 3.1 的等效均匀模型为 $c_{\mathrm{eff}}=3,\kappa_{\mathrm{eff}}=3/2,e_{\mathrm{eff}}=0$。当端点伸长为 $2$ 且短路时，它也给 $T=3,D=0$，但整个内域的电场为零。于是同一端点映射可以同时对应这两种不同的电势分布。

## 3.3 改变边界量与改变抵消条件

仍用第 3.2 节的两层，先固定 $D=0$，再给予共同应力 $T$。每层有
$$
E_i=-\beta_i T,\qquad \varepsilon_i=\alpha_iT .
$$
当 $T\ne0$，局部 $E_i$ 非零，但加权和 $V=-\mathcal B T=0$。若反过来假设同一双层在端点短路时应逐层满足 $E_1=E_2=0$，则 $D=e_1\varepsilon_1=e_2\varepsilon_2$，且共同应力给 $\varepsilon_1=\varepsilon_2=T/2$。相反耦合符号迫使 $T=0$。这与 $\Delta u=2$ 的解矛盾，因此端点短路只约束电场的积分。

若改变两层长度，即使符号仍相反，$\mathcal B$ 也可能重新变为非零。比如保持其他数据不变而取 $\ell_1=2,\ell_2=1$，则 $\mathcal A=1,\mathcal B=1/3,\mathcal C=2$。当 $T=3$、$V=0$ 时，现在需要 $D=1/2$；若固定 $D=0$、仍取 $T=3$，则反而得到 $V=-1$。层内本构式保持相同，但整体抵消条件已因积分权重改变。

## 练习

<div data-mb-exercise="piezo-opposite-signs-zero-net-strain">

**练习 3.1.** 用第 3.2 节的等长双层，改取 $T=0,V=4$，并以 $u(0)=\varphi(0)=0$ 为参考。求 $D$、两层的应变和电场、界面位移 $u(1)$ 及端点位移差。

</div>

<div data-mb-exercise="piezo-opposite-signs-unequal-lengths">

**练习 3.2.** 把第 3.2 节的长度改为 $2$ 与 $1$，其余参数保持原值。对于 $T=3,V=0$，求两层电场与 $\Delta u$，核对两段的电势降相加确为零。

</div>

<div data-mb-exercise="piezo-weighted-cancellation-mismatched-layers">

**练习 3.3.** 取 $\ell=(1,2)$，第 1 层参数为 $(2,1,1)$，第 2 层为 $(5,-1,1)$，每组依次是 $(c,e,\kappa)$。验证总体耦合是否消失。若 $T=6,D=0$，求两层电场、总位移差与端电压。

</div>

<div data-mb-exercise="piezo-terminal-equivalent-internal-potential">

**练习 3.4.** 对第 3.2 节的等长双层与命题 3.1 的对应均匀模型，均取 $\Delta u=2,V=0$。求两模型各自的界面位置 $x=1$ 的电势及总内能，统一取 $\varphi(0)=0$。说明哪一项说明了端点数据无法辨别内部状态。

</div>

<div data-mb-exercise="piezo-one-layer-field-zero-boundary-voltage">

**练习 3.5.** 仍用第 3.2 节的等长双层并固定 $T=3$。分别求使 $E_1=0$ 和使 $E_2=0$ 所需的端电压 $V$。是否有一个 $V$ 能让两层电场同时为零？

</div>
