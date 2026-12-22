# 第九章　折射角已经知道，界面两侧的振幅怎样算

第一章能用相位或光程解释光线转向哪里，却不能仅凭角度知道玻璃表面反回来多少光。斜着照同一块表面，方向一样，只是把电场的偏振转了九十度，反射也会变。我们要保留电场和磁场这两份信息：界面上一份条件要求电场切向连续，另一份同时要求磁场切向连续，二者才一起定出振幅。

## 9.1 哪些量在界面上连续

取界面 $z=0$，媒质 $1,2$ 分别在 $z<0,z>0$ 中。每侧设 $\varepsilon_i,\mu_i>0$ 为实常数，$\mathbf D=\varepsilon_i\mathbf E,\ \mathbf B=\mu_i\mathbf H$。这是均匀、各向同性、无耗线性媒质的模型。界面固定，假设没有自由面电荷、自由面电流，也没有任何集中在界面的奇异场项。每侧无体源，使用
$$
\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad
\nabla\times\mathbf H=\partial_t\mathbf D,\qquad
\nabla\cdot\mathbf D=\nabla\cdot\mathbf B=0.
$$

**命题 9.1（无源平界面的跳条件）。** 在有光滑单侧迹的情形，令 $[F]=F_2-F_1$，取法向 $\mathbf n=\mathbf e_z$。上述 Maxwell 方程在整个区域分布意义成立，当且仅当每侧方程与下列界面条件同时成立：
$$
\mathbf n\times[\mathbf E]=\mathbf n\times[\mathbf H]=0,\qquad
\mathbf n\cdot[\mathbf D]=\mathbf n\cdot[\mathbf B]=0. \tag{9.1}
$$

**证明。** 对任一分片场写成 $F=F_1\mathbf1_{z<0}+F_2\mathbf1_{z>0}$。求空间导数时，界面指标的导数给一个 $\mathbf n\delta_{z=0}$ 乘跳值 $[F]$；这一式也可对测试函数分布积分分部逐侧得到。旋度与散度的界面系数分别为 $\mathbf n\times[F]$、$\mathbf n\cdot[F]$。因界面静止，时间导数不会产生对应的界面项。无源方程只允许这些界面系数全为零；反过来若系数为零，面项消失，只剩各侧已经满足的方程，所以整体方程成立。

电场的法向分量不是总要连续；当 $\varepsilon$ 变化时，连续的是法向电位移。算反射振幅时若误把所有六个场分量都规定连续，一般会得到相互矛盾的条件。

## 9.2 两种偏振用同一条切向导纳公式

取角频率 $\omega>0$，用复相量 $E,H$ 乘 $e^{i(\kappa x+k_z z-\omega t)}$ 的实部表示物理场；大写不加黑时也允许指复振幅分量。定义
$$
k_i=\omega\sqrt{\varepsilon_i\mu_i},\qquad q_i=\sqrt{k_i^2-\kappa^2}>0
$$
在本章先假设 $0\le\kappa<\min(k_1,k_2)$。相位沿界面须一致，于是给定入射切向波数 $\kappa$，反射和透射取同一个切向波数。沿 $+z$ 行波用 $k_z=q_i$，沿 $-z$ 行波用 $k_z=-q_i$。这给回第一章的关系 $\kappa=k_1\sin\theta_1=k_2\sin\theta_2$，角度从界面法向量起算。

在 $xz$ 入射平面内，以 $s$ 表示电场沿 $y$ 的偏振，以 $p$ 表示电场在 $xz$ 平面内的偏振。定义振幅 $A$ 为**电场的切向分量**：$s$ 态用 $E_y$，$p$ 态用 $E_x$。它们相应的配对磁场量是 $G=-H_x$ 与 $G=H_y$，也即取 $H\times \mathbf n$ 沿电场切向方向的分量。

**命题 9.2（切向导纳）。** 对上述两种偏振，沿 $+z$ 的行波满足 $G=Y_i A$，沿 $-z$ 的行波满足 $G=-Y_i A$，其中
$$
Y_i^{s}=\frac{q_i}{\mu_i\omega},\qquad
Y_i^{p}=\frac{\varepsilon_i\omega}{q_i}. \tag{9.2}
$$

**证明。** 把相量代入 Maxwell 方程，有 $k\times E=\omega\mu_iH,\ k\times H=-\omega\varepsilon_i E$ 以及 $k\cdot E=0$，其中 $k=(\kappa,0,k_z)$。对 $s$ 态，$E=(0,A,0)$ 给 $-H_x=k_z A/(\omega\mu_i)$。对 $p$ 态，$E_z=-\kappa A/k_z$，所以
$$
H_y=\frac{k_z A-\kappa E_z}{\omega\mu_i}
=\frac{\kappa^2+k_z^2}{\omega\mu_i k_z}\,A=\frac{\varepsilon_i\omega}{k_z}A.
$$
代入正、负 $k_z$ 得（9.2）。另外，旋度方程的法向分量直接给 $\omega B_z=\kappa E_y$、$-\omega D_z=\kappa H_y$。在同一切向相位下，切向的连续也保证了这两个法向条件，所以不需再为振幅添加独立方程。

## 9.3 同一份边界数据，振幅比与功率比不是一回事

**定理 9.3（Fresnel 振幅与功率平衡）。** 在以上模型中，固定一种偏振，以单位入射切向电场振幅从媒质 $1$ 入射，无从媒质 $2$ 射回的波。令 $r,t$ 分别为反射和透射的切向电场振幅，则
$$
r=\frac{Y_1-Y_2}{Y_1+Y_2},\qquad t=\frac{2Y_1}{Y_1+Y_2}. \tag{9.3}
$$
相应的反射、透射功率比例为
$$
\mathcal R=|r|^2,\qquad \mathcal T=\frac{Y_2}{Y_1}|t|^2,\qquad
\mathcal R+\mathcal T=1. \tag{9.4}
$$
这里每一种偏振用自己的（9.2），且 $p$ 态的振幅符号指固定 $x$ 方向的切向分量；若另给反射偏振的单位向量选相反方向，记下的 $r$ 可差一个负号，功率不变。

**证明。** 切向 $E,H$ 连续，按命题 9.2 就是 $1+r=t$ 与 $Y_1(1-r)=Y_2t$。两侧导纳都为正，联立可唯一得到（9.3）。两复相量的实振荡量相乘后作时间平均，只保留复数与其共轭相配的项，因此法向平均 Poynting 通量为 $\tfrac12\operatorname{Re}(A\overline G)$。向右行波给 $Y|A|^2/2$，向左行波给其负值。若同一侧两波叠加，将 $A=A_++A_-$、$G=Y(A_+-A_-)$ 代入，两个交叉项的和为纯虚数，故净平均通量仍是两份行波通量之差。把反射、透射通量的大小除以入射通量 $Y_1/2$，得（9.4）；最后代（9.3），或者直接用两切向量连续使净通量相同，均可验证守恒。

**例题 9.4（同一角度的两个答案）。** 取两侧 $\mu$ 相同，选择归一化使 $\mu\omega=1$。若 $\kappa=4,\ q_1=3,\ q_2=8$，则 $Y^s_1=3,Y^s_2=8$，而 $k_1^2=25,k_2^2=80$ 给 $Y^p_1=25/3,Y^p_2=10$。所以 $r_s=-5/11$、$r_p=-1/11$，对应反射功率各为 $25/121$、$1/121$。折射方向相同，两类振幅的边界水准却不一样。沿法向入射时则有 $Y_i^s=Y_i^p=\sqrt{\varepsilon_i/\mu_i}$，同一媒质的两类结果合并。

### 延伸阅读

可与 [David Tong 的 Electromagnetism 讲义，Electromagnetism in Matter](https://davidtong.org/teaching/electromagnetism/) 中的反射、折射推导对照，特别注意各书是用切向电场、还是用随波转动的偏振基来记振幅。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 两侧 $\mu$ 相同，且 $k_2=2k_1$。对法向入射求 $r,t,\mathcal R,\mathcal T$，并用磁场切向连续直接核对。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 继续例题 9.4，求两种偏振的 $t,\mathcal T$，说明为什么用 $|t|^2$ 当作透射功率会算错。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 取 $\varepsilon_2=4\varepsilon_1,\ \mu_2=4\mu_1$。求法向入射的波数比、反射和透射振幅。这个例子能否用“波数变了就一定有反射”解释？

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 在均匀无耗区，同一种偏振的正、负向行波的切向电场分别是 $A_+e^{iqz}$ 与 $A_-e^{-iqz}$。证明它们的总法向平均功率密度和位置无关，即使总电场的平方模会随 $z$ 变化。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 在同一切向波数处改由媒质 $2$ 入射，求新的反射、透射振幅。证明以通量开方归一化的透射振幅 $\sqrt{Y_2/Y_1}\,t_{12}$ 和 $\sqrt{Y_1/Y_2}\,t_{21}$ 相同。

</div>
