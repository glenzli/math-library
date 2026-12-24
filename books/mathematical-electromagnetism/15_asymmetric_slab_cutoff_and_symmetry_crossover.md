# 第十五章　接近截止时，哪一边的光场尾巴占了多数

同一支模式刚达到截止时，较高折射率的一侧先失去约束，那里指数尾越来越长。但若两边包层几乎一样，“只有一条尾巴变长”的近似就会失效，两边会一起拉长。本章把厚度增量和包层差同时缩放，给出从单侧尾占优到两侧平分的具体公式。先区分两种次序：一是固定材料去逼截止，二是先让材料恢复对称。

## 15.1 稍超过截止，先看左包层的衰减率

沿用第十四章，固定频率与三区材料，设 $q_0>0$。选定分支 $j$，令 $d=d_j^*+s$，$s>0$，用 $\delta=q_L$ 表示左侧衰减率。则
$$
p(\delta)=\sqrt{p_0^2-\delta^2},\qquad
q_R(\delta)=\sqrt{q_0^2+\delta^2}.
$$

**命题 15.1（非对称截止的平方律）。** 对固定非对称程度 $q_0>0$，当 $s\downarrow0$ 时，
$$
\delta=\frac{p_0^2}{\eta_L}s+O(s^2),\qquad
\beta^2-k_L^2=\frac{p_0^4}{\eta_L^2}s^2+O(s^3).
\tag{15.1}
$$

**证明。** 在 $\delta=0$ 附近，$p=p_0+O(\delta^2)$、$\theta_L=\eta_L\delta/p_0+O(\delta^3)$、$\theta_R=\theta_*+O(\delta^2)$，最后一式用到 $q_0>0$。相位方程 $F(\delta,d)=p(\delta)d-\theta_L(\delta)-\theta_R(\delta)-j\pi=0$ 在 $(0,d_j^*)$ 成立；其偏导数 $F_\delta=-\eta_L/p_0,\ F_d=p_0$。把 $\theta_L$ 暂按同一表达式延到负 $\delta$，便可应用通常的隐函数定理得 $\delta'(d_j^*)=p_0^2/\eta_L$。对 $s>0$ 得到的根为正，正是第十四章的唯一物理解。再平方即得第二式。

若先令左右相同，写 $\eta=\eta_L=\eta_R$、$q_0=0$，则物理支上 $q_R=\delta$，右侧相位的一阶项不再为零，而与左侧相同。此时 $\delta=p_0^2s/(2\eta)+O(s^2)$，对应的截止厚度用 $d_j^*=j\pi/p_0$。两种先后次序的斜率差一倍，不能将固定非对称的余项当成对 $q_0$ 一致的估计。

## 15.2 一份标量平方范数如何分配在两侧

把导模取实，并以 $U(0)=1$ 归一。按第十四章的相位式，右端 $U(d)=(-1)^j\cos\theta_R/\cos\theta_L$；两个包层的标量 $L^2$ 平方范数分别是
$$
L_{\rm tail}=\frac1{2\delta},\qquad
R_{\rm tail}=\frac{(\cos\theta_R/\cos\theta_L)^2}{2q_R}.
\tag{15.2}
$$
芯层的范数在截止附近有界：长度 $d$ 有界，且余弦振幅的归一因子 $1/\cos\theta_L$ 趋于一。若固定 $q_0>0$ 再令 $\delta\downarrow0$，只有左侧范数发散，归一化后左包层几乎占全部。若先令两侧相同，则两边的范数相等并一起发散，每边各占一半。这里说的是所选电场或磁场**标量**的平方积分，而不是把 TE 和 TM 的电磁能量密度互相等同。

## 15.3 让包层差和超出截止的厚度一起趋零

固定 $\varepsilon_c,\varepsilon_L,\omega,\mu$，令 $\varepsilon_R\uparrow\varepsilon_L$，故 $q_0\downarrow0,\ \eta_R\to\eta_L=\eta$。保持阶数 $j$，并令每块薄层的超截止量 $s=d-d_j^*(q_0)>0$。取
$$
\xi=\lim_{q_0\downarrow0}\frac{p_0^2s}{\eta q_0}\in[0,\infty).
$$

**定理 15.2（非对称尾的过渡尺度）。** 在上述缩放下，
$$
\frac{\delta}{q_0}\longrightarrow u
=\frac{(1+\xi)^2-1}{2(1+\xi)},\qquad
\frac{L_{\rm tail}}{\|U\|_{L^2(\mathbb R)}^2}
\longrightarrow \frac{\sqrt{1+u^2}}{\sqrt{1+u^2}+u}.
\tag{15.3}
$$

**证明。** 用截止厚度处的等式消去第 $j$ 阶常数，相位式可整理为
$$
p_0 s=(p_0-p)d+\theta_L+\theta_R-\theta_* .
$$
右侧各项非负，故 $\arctan(\eta\delta/p_0)\le\theta_L\le p_0 s$，推出 $\delta=O(s)$，从而 $\delta/q_0$ 有界。把等式除以 $\eta q_0/p_0$。$p_0-p=O(\delta^2)$、$d$ 有界，所以第一项消失；$\theta_L$ 的比值趋向 $\delta/q_0$ 的相应子列极限。由于 $q_R=q_0\sqrt{1+(\delta/q_0)^2}$，$\theta_R-\theta_*$ 的比值趋向 $\sqrt{1+u^2}-1$。任何子列极限必须满足 $\xi=u+\sqrt{1+u^2}-1$。右侧对 $u\ge0$ 严格递增，从零到无穷，因此唯一，并可直接解为式（15.3）中的值。最后两侧角度趋零，芯层范数有界，代入（15.2）并除以左侧范数，得到相应的尾比例；当 $u=0$ 时同样成立。

小 $\xi$ 下过渡先接到固定非对称时的单侧斜率；大 $\xi$ 下，两侧尾比例趋于平分。这是在已得出的过渡函数内部看其两端，不是把任意变化的材料参数都塞进固定非对称的展开。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 对第 14.2 题的材料，分别求 TE 与 TM 在各自截止处 $\delta/s$ 的极限，并比较同样超出各自阈值的厚度时，哪一侧的衰减更慢。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 先令两侧包层相同，直接从（14.1）求 $\delta/s$，核对与固定非对称材料的结果相差一倍。为何把 $q_0\to0$ 直接代进式（15.1）的误差项没有理由成立？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 固定非对称材料，令整个标量模态的 $L^2$ 范数为一。由界面匹配和（15.2）求逼近截止时 $|U(0)|$ 的首项，指出它趋零是否代表左尾的总平方范数消失。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 从 $\xi=u+\sqrt{1+u^2}-1$ 直接求 $u$，并分别给出 $\xi\downarrow0$ 和 $\xi\to\infty$ 时 $u$ 的两项展开。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 在过渡尺度 $\xi=1$ 时求 $\delta/q_0$、$q_R/q_0$ 和归一标量场的左尾范数占比。与固定非对称、完全对称两个端点比较。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
