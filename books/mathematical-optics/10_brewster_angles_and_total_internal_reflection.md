# 第十章　有时反射恰好消失，有时全反射却仍有场

沿玻璃表面越斜地看，通常越能看见反光。但把偏振选对，在某个斜角反射反而恰好消失。另一头，从折射率高的一侧向低的一侧斜着照，超过临界角后透射功率变成零，表面另一侧却并非完全没有电磁场。本章要把两个容易混淆的断言分开：反射振幅为零，和穿过界面的平均功率为零。

## 10.1 Brewster 角是一个导纳相等的点

沿用第九章的平界面、切向电场振幅和时间因子。先假定两侧磁导率相同，为 $\mu>0$，而 $\varepsilon_1,\varepsilon_2>0$ 且不同。弹性反射的角频率相同，$k_i=\omega\sqrt{\mu\varepsilon_i}$，$\kappa=k_i\sin\theta_i$，$q_i=k_i\cos\theta_i$。

**定理 10.1（非磁对比界面的 Brewster 零点）。** 在两侧都传播、法向波数均为正的角度中：

- $s$ 偏振没有零反射点。
- $p$ 偏振恰有一个零反射角 $\theta_{\rm B}$，满足
  $$
  \tan\theta_{\rm B}=\sqrt{\frac{\varepsilon_2}{\varepsilon_1}}
      =\frac{k_2}{k_1},\qquad
  \theta_{\rm B}+\theta_2=\frac{\pi}{2}. \tag{10.1}
  $$

**证明。** 由（9.3）零反射当且仅当 $Y_1=Y_2$。对 $s$ 态且 $\mu$ 相同，这要求 $q_1=q_2$，即 $k_1^2=k_2^2$，与两介电常数不同矛盾。对 $p$ 态，要求 $\varepsilon_1 q_2=\varepsilon_2 q_1$。在两根均为正时平方是等价的，代入 $q_i^2=\omega^2\mu\varepsilon_i-\kappa^2$ 并约去非零的 $\varepsilon_1-\varepsilon_2$，得到
$$
\kappa_{\rm B}^2=\frac{\omega^2\mu\varepsilon_1\varepsilon_2}{\varepsilon_1+\varepsilon_2}.
$$
这个值严格小于 $\min(k_1^2,k_2^2)$，因此确实在传播区域内，且只对应一个 $0<\theta_{\rm B}<\pi/2$。它同时给 $\sin^2\theta_{\rm B}=\varepsilon_2/(\varepsilon_1+\varepsilon_2)$，$\sin^2\theta_2=\varepsilon_1/(\varepsilon_1+\varepsilon_2)$。两角都在第一象限，所以相加为 $\pi/2$，并得到切线公式。

若两侧磁导率不同，$Y_i^s$ 也带上不同的 $1/\mu_i$，上述 $s$ 态不可能消反射的理由就不成立。本节不是对任何参数界面的普遍排序。即便在 $p$ 态反射为零时，另一偏振通常仍反射，因此“这一束全不反光”还要求入射偏振只有 $p$ 分量。

## 10.2 当透射波数变成虚数

回到 $\varepsilon_i,\mu_i>0$ 实常数的一般无耗界面。若 $k_1>k_2$，且 $k_2<\kappa<k_1$，入射侧仍有 $q_1=\sqrt{k_1^2-\kappa^2}>0$，透射侧却不再有实的法向波数。记
$$
\chi=\sqrt{\kappa^2-k_2^2}>0.
$$
在 $z>0$ 的无外部入射模型中，选法向波数 $q_2=i\chi$：相位因子 $e^{i q_2 z}=e^{-\chi z}$ 在深处衰减。另一个根会让振幅向深处指数增长，不适于这个半空间边界问题。

**定理 10.2（全内反射的相位和功率）。** 在以上条件下，第九章的（9.3）仍适用，但用复数 $q_2=i\chi$，得到
$$
Y_2^s=i\frac{\chi}{\mu_2\omega},\qquad
Y_2^p=-i\frac{\varepsilon_2\omega}{\chi}.
$$
对相应偏振写 $Y_2=iB_2$，$B_2\in\mathbb R$。则
$$
r=\frac{Y_1-iB_2}{Y_1+iB_2},\qquad |r|=1,\qquad
\arg r=-2\arctan(B_2/Y_1)\pmod{2\pi}. \tag{10.2}
$$
两类偏振的透射场通常有非零振幅，但其法向平均能流为零。这里的“全”指反射功率占全部入射功率，不指透射侧的每一个场分量都为零。

**证明。** 即使 $k_z$ 为复数，相量的旋度代数式仍成立；色散式要用复双线性点积 $k\cdot k=\kappa^2+k_z^2=k_2^2$，不是用 $\kappa^2+|k_z|^2$。按命题 9.2 的同一代数计算，便得上面的两个导纳。切向匹配仍为 $1+r=t,\ Y_1(1-r)=iB_2t$。分母 $Y_1+iB_2$ 的实部 $Y_1$ 为正，故解唯一，且分子与分母共轭，使 $|r|=1$ 并给（10.2）。透射切向振幅 $t=2Y_1/(Y_1+iB_2)\ne0$，而深度 $z$ 处 $G=iB_2 A$，所以法向平均通量 $\frac12\operatorname{Re}(A\overline G)$ 为零。入射侧反射功率比例是 $|r|^2=1$，和零透射通量一致。

在这个约定中，$B_2^s>0,\ B_2^p<0$，所以同一角度的反射对两个偏振可以附加不同相位；一般的线偏振叠加因而可能变成椭圆偏振。若使用另一套反射光偏振基，先把振幅符号对应好再比较相对相位。

## 10.3 倏逝场可以沿着界面带能流

**命题 10.3（$s$ 倏逝场的沿面功率）。** 在定理 10.2 的条件下，对 $s$ 倏逝场，设在界面上的透射电场振幅为 $A_0$。媒质 $2$ 中的时间平均 Poynting 向量为
$$
\langle \mathbf S\rangle
=\frac{\kappa}{2\mu_2\omega}|A_0|^2 e^{-2\chi z}\,\mathbf e_x.
\tag{10.3}
$$
所以它沿界面而不穿过界面。振幅的 $1/e$ 深度是 $1/\chi$，而平均沿面功率降到 $1/e$ 的深度是 $1/(2\chi)$。

**证明。** 省略共同因子 $e^{i\kappa x-\chi z-i\omega t}$，电、磁振幅为
$$
E=(0,A_0,0),\qquad
H=\frac1{\mu_2\omega}(-i\chi A_0,\ 0,\ \kappa A_0),
$$
这是 $k\times E=\omega\mu_2H$ 直接给出的。计算 $\frac12\operatorname{Re}(E\times\overline H)$，$x$ 分量为 $\kappa|A_0|^2/(2\mu_2\omega)$，$z$ 分量在取实部前为纯虚数；把相量的深度因子与其共轭相乘，得（10.3）。于是两个指数尺度分别是所写的数值。

**例题 10.4（靠近临界角，不能把场全说成零）。** 若 $\kappa$ 从大于 $k_2$ 的一侧趋向 $k_2$，则 $\chi\to0^+$。$s$ 导纳趋零、$p$ 导纳的绝对值趋无穷，由（9.3）有 $r_s\to1,r_p\to-1$。此时 $p$ 透射切向振幅确实趋零，但其 $E_z=-\kappa E_x/q_2$ 含一个趋零的分母，也可能保有非零极限。这个极限不能用单独一个场分量猜测。

### 延伸阅读

关于倏逝平面波与界面能流，参见 MIT 6.013 的 [Electromagnetics and Applications，第九章](https://ocw.mit.edu/courses/6-013-electromagnetics-and-applications-spring-2009/MIT6_013S09_chap09.pdf)；对应本章符号时，尤其要注意选取使透射场向深处衰减的那个复波数根。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 两媒质磁导率相同、$\varepsilon_2=4\varepsilon_1$。求 $\theta_{\rm B}$、相应透射角和 $q_2/q_1$，并算该角处的 $s$ 偏振反射功率。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 在两侧 $\mu$ 相同、归一化 $\mu\omega=1$ 的模型中，取 $k_1=5,k_2=3,\kappa=4$。求两类反射振幅，核对其模均为一并比较主辐角的正负。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 固定 $k_1>k_2>0$，在全内反射侧令 $\kappa\downarrow k_2$。求两类的 $r$ 极限。对单位切向 $p$ 入射，再求界面上透射侧 $E_z$ 的极限，说明为什么 $t_p\to0$ 并不等于全部电场都趋零。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 对 $s$ 倏逝场，分别求电场振幅降到界面值一半、沿面平均功率降到界面值一半的深度。无论在哪个深度，法向平均功率是多少？

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 在 $\mu_1=\mu_2$、$\varepsilon_1>\varepsilon_2$ 的情形下，从高折射率一侧入射。证明 Brewster 角严格小于全内反射的临界角；取 $\varepsilon_1=4\varepsilon_2$ 给出两角的精确表达。

</div>
