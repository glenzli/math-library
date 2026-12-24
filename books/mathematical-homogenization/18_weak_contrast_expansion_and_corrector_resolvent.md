# 第十八章　材料差异很小时，哪一阶开始看见纹理

导热系数如果只是在一个常数附近轻轻起伏，第一眼看过去，平均导热率似乎就够了。实际上，热流会因为纹理重新安排自己的局部梯度，这个调整对平均通量产生了第二阶影响。我们先把正确子方程改写成一个有界算子的逆，再逐阶读取系数。这样不必把一串形式级数当成证明，也可以给出截断之后还剩多少。

## 18.1 用梯度投影把正确子方程压成一个逆

设体积为一的周期胞 $Y=(0,1)^d$，标量导率为
$$
a_\epsilon(x)=a_0(1+\epsilon b(x)),\qquad
a_0>0,\quad b\in L^\infty(Y;\mathbb R),\quad
|\epsilon|\beta<1,\qquad \beta=\|b\|_\infty.
$$
写 $\bar b=\int_Yb$ 与 $\operatorname{Var}(b)=\int_Y(b-\bar b)^2$。给定宏观梯度 $\xi$，按[第四章](04_continuous_periodic_cell_and_dual_energy.md)的周期胞问题取平均为零的正确子 $\phi_\xi$，记 $g_\xi=\nabla\phi_\xi$。与所有周期梯度正交的，是整个通量 $(1+\epsilon b)(\xi+g_\xi)$，不是其中的 $g_\xi$ 本身。

记 $\mathcal G$ 为 $L^2(Y;\mathbb R^d)$ 中的闭子空间，元素是周期一阶 Sobolev 势的梯度。令 $\Gamma$ 为投影到 $\mathcal G$ 的正交投影，其 Fourier 表达见[第十六章](16_two_phase_polarization_and_hashin_shtrikman_bounds.md)：非零频率 $k$ 上的矩阵为 $kk^{\mathsf T}/|k|^2$，零频投影为零。定义
$$
W\xi=\Gamma(b\,\xi),\qquad Tg=\Gamma(bg)\quad(g\in\mathcal G).
$$
$T$ 是 $\mathcal G$ 上的自伴算子，$\|T\|\le\beta$；与任意 $g\in\mathcal G$ 配对可见 $W^*g=\langle bg\rangle$，其中平均符号表示在 $Y$ 上积分。因为 $\Gamma$ 抛弃常数，还可用 $b-\bar b$ 算 $W$，于是 $\|W\|^2\le \operatorname{Var}(b)$。

**命题 18.1（正确子与有效张量的精确公式）。** 若 $A_\epsilon^*$ 为有效导率张量，则
$$
g_\xi=-\epsilon(I+\epsilon T)^{-1}W\xi,\qquad
\frac{A_\epsilon^*}{a_0}
=(1+\epsilon\bar b)I-\epsilon^2 W^*(I+\epsilon T)^{-1}W .
\tag{18.1}
$$

**证明。** 对通量应用 $\Gamma$，由于 $\Gamma\xi=0$、$\Gamma g_\xi=g_\xi$，方程变成 $(I+\epsilon T)g_\xi=-\epsilon W\xi$。有 $\|\epsilon T\|<1$，所以逆由收敛的 Neumann 级数给出。求平均通量时，$\langle g_\xi\rangle=0$，于是
$$
\frac{A_\epsilon^*\xi}{a_0}=(1+\epsilon\bar b)\xi+\epsilon\langle b g_\xi\rangle .
$$
在最后一项用 $W^*$ 并代入 $g_\xi$，即得到张量公式。$T$ 的自伴性和小反差条件使 $I+\epsilon T$ 严格正定，因此（18.1）的修正总是从算术平均张量减去一个半正定矩阵。若 $\epsilon\ne0$，方向 $\xi$ 恰达到算术平均，当且仅当 $W\xi=0$。

## 18.2 二阶看方差方向，三阶开始看耦合

**定理 18.2（带余项的弱反差展开）。** 令 $B_2=W^*W$、$B_3=W^*TW$。则
$$
\frac{A_\epsilon^*}{a_0}
=(1+\epsilon\bar b)I-\epsilon^2 B_2+\epsilon^3 B_3+R_4(\epsilon),
\qquad
\|R_4(\epsilon)\|\le
\frac{|\epsilon|^4\beta^2\operatorname{Var}(b)}{1-|\epsilon|\beta}.
\tag{18.2}
$$
其中
$$
B_2=\sum_{k\ne0}|\widehat b(k)|^2\frac{kk^{\mathsf T}}{|k|^2},
\qquad
(B_3)_{ij}=\int_Y b(x)\,W e_i(x)\cdot W e_j(x)\,dx .
\tag{18.3}
$$

**证明。** 展开（18.1）中的逆为 $I-\epsilon T+\epsilon^2 T^2-\cdots$。余下项由几何级数的算子范数界控制，即（18.2）。对 $B_2$，$W\xi$ 在频率 $k\ne0$ 上等于 $\widehat b(k)\frac{kk^{\mathsf T}}{|k|^2}\xi$；投影的平方仍等于自身，Parseval 等式给第一条求和式。对 $B_3$，$W e_i$ 已是梯度，故其与 $\Gamma(bW e_j)$ 的配对等于直接与 $bW e_j$ 配对，给第二条公式。

于是 $B_2$ 的迹为 $\operatorname{Var}(b)$，但矩阵各方向的值还记得 Fourier 频率的朝向。如果 $b$ 只沿一条坐标方向变化，$B_2$ 沿这条垂直于层的方向有修正，其余方向全为零。三阶多出来的 $b$ 在物理空间逐点相乘：换到频域，就是非零 Fourier 模之间有相位的卷积。所以二阶能由各频率的模平方给出，而三阶一般已经不是同一份功率谱能决定的了。

## 18.3 一条层状纹理作为符号和系数检查

令 $b(x)=\cos(2\pi x_1)$。对 $e_1$，$W e_1=b e_1$；其他坐标方向投影为零。故 $B_2=\tfrac12 e_1e_1^{\mathsf T}$，而 $B_3=0$，因为 $\int_Y b^3=0$。所以垂直层的有效导率除以 $a_0$ 为 $1-\epsilon^2/2+O(\epsilon^4)$，平行层的恰为一。用一维调和平均还可直接得到垂直值 $\sqrt{1-\epsilon^2}$：令 $t=\tan(\vartheta/2)$，圆周积分 $(2\pi)^{-1}\int_0^{2\pi}(1+\epsilon\cos\vartheta)^{-1}d\vartheta$ 变为 $(1/\pi)\int_{\mathbb R}[(1+\epsilon)+(1-\epsilon)t^2]^{-1}dt$，等于 $1/\sqrt{1-\epsilon^2}$。这独立核对了二阶负号，但下一章会用一份两维纹理，展示三阶不一定消失。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 若 $b$ 为常数 $c$，分别从胞方程和（18.1）读出 $g_\xi$ 与 $A_\epsilon^*$。为什么这时 $\|b\|_\infty$ 仍可非零但没有二阶效果？

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 在二维取 $b(x)=\cos(2\pi(x_1+x_2))$，求 $B_2,B_3$。给出一个沿它实际达到算术平均的非零方向，并说明另一个主方向为何降低。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 在 $a_\epsilon=a_0(1+\epsilon b)$ 中把 $\bar b$ 移入参考导率，写成 $a_\epsilon=\widetilde a_0(1+\widetilde\epsilon(b-\bar b))$。求 $\widetilde a_0,\widetilde\epsilon$，并检查两种表示的二阶修正为什么一致。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 若 $\|b\|_\infty\le2,\operatorname{Var}(b)=1$，取 $\epsilon=1/8$。给出无量纲余项 $\|R_4\|$ 的明确上界，并说明为何即使知道三阶系数为零，也不能直接把这个上界改成五阶。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 假设 $b$ 只依赖 $x_1$，但不要求均值为零。求 $B_2,B_3$ 在层法向上的读数，验证其中三阶系数是 $\int b(b-\bar b)^2$，一般不是中心三阶矩本身。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
