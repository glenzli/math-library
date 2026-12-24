# 第二十四章　阻尼明明在耗能，为什么慢圆反而越画越大

给上一章的陀螺模型加一点阻尼，原能量会往下掉。若能量本身是距离原点的平方，这通常把轨道推向中心；但上一章的慢圆越大，原能量越负。因此有一个反过来的可能：能量在下降，速度和位置却一起长大。本章先用各向相同的阻尼算出两根往哪边移，再证明只沿一个方向耗能也不会消掉这个失稳。判断落在虚轴哪一边，需要看谱而不能只看耗散符号。

## 24.1 各向同性阻尼下，两个根的实部方向相反

在平面线性模型中加入常数 $d>0$：
$$
 \ddot q+(2\Omega J+dI)\dot q-\kappa q=0,\qquad
 \Omega,\kappa>0.
 \tag{24.1}
$$
原能量 $E$ 仍按 (23.2) 定义，现在有 $\dot E=-d|\dot q|^2$。复数坐标的特征方程为
$$
 p(\lambda,d)=\lambda^2+(d+2i\Omega)\lambda-\kappa=0.
 \tag{24.2}
$$

**定理 24.1（一次耗散即可产生增长根）。** 对任意 $d>0$，(24.2) 两根中恰有一根实部为正、一根实部为负。因此实平面系统存在指数增长解。若原无阻尼系统满足 $\Omega^2>\kappa$，写 $\nu,\omega_\pm$ 同 (23.5)，则小阻尼下，
$$
 \begin{aligned}
 \lambda_{\mathrm{slow}}(d)
     &=-i\omega_-+\frac{\omega_-}{2\nu}d+O(d^2),\\
 \lambda_{\mathrm{fast}}(d)
     &=-i\omega_+-\frac{\omega_+}{2\nu}d+O(d^2).
 \end{aligned}
 \tag{24.3}
$$

**证明。** 若有纯虚根 $i\eta$，方程的虚部给 $d\eta=0$，从而 $\eta=0$；代回却与 $\kappa>0$ 矛盾。任一根 $\lambda_1$ 非零，另一根为 $\lambda_2=-\kappa/\lambda_1$，所以
$$
 \operatorname{Re}\lambda_2
   =-\kappa\,\operatorname{Re}\lambda_1/|\lambda_1|^2.
$$
两根的实部非零且异号。对于实平面方程，复函数 $z=e^{\lambda_1t}$ 给出实轨道 $(\operatorname{Re} z,\operatorname{Im} z)$，故有正实部就确有增长解。稳定无阻尼时两根 $-i\omega_\pm$ 简单；对 $p(\lambda(d),d)=0$ 在 $d=0$ 求导，得到
$$
 \lambda'(0)=-\frac{\lambda(0)}{2\lambda(0)+2i\Omega}.
$$
代入两个不同的 $\omega_\pm$，得到 (24.3)。

对增长根 $\lambda$，在 $z=e^{\lambda t}$ 上有
$$
 E(t)=\tfrac12(|\lambda|^2-\kappa)e^{2\operatorname{Re}\lambda t},
 \qquad
 \dot E(t)=-d|\lambda|^2e^{2\operatorname{Re}\lambda t}.
$$
由于指数增长，后一式要求前一式的系数是负的。耗去能量与增长没有矛盾：$\dot E<0$ 并未给出到原点距离下降的结论。一般耗散诱导失稳的更广背景可参阅 [Bloch、Krishnaprasad、Marsden 与 Ratiu 的研究](https://www.cds.caltech.edu/~marsden/bib/1994/01-BlKrMaRa1994/)；上述根的异号是本模型自己的计算。

## 24.2 不等方向的阻尼：先排除在虚轴上的根

令阻尼为非零实对称半正定矩阵 $D$，不要求两个方向阻尼相同：
$$
 \ddot q+(2\Omega J+D)\dot q-\kappa q=0 .
 \tag{24.4}
$$
此时 $\dot E=-\dot q^{\mathsf T}D\dot q\le0$。代入指数解，二次特征矩阵为
$$
 Q_D(\lambda)=(\lambda^2-\kappa)I+\lambda(2\Omega J+D).
$$
若它有非零核向量，就给一阶状态空间的一个特征模。展开其两个对角元与两个非对角元，得实际特征四次式
$$
 \det Q_D(\lambda)=(\lambda^2-\kappa)^2+
    (\operatorname{tr}D)\lambda(\lambda^2-\kappa)
    +(\det D+4\Omega^2)\lambda^2 .
 \tag{24.5}
$$

**引理 24.2（非零半正定阻尼排除纯虚根）。** 在 (24.4) 下，$\det Q_D$ 在虚轴上没有根。

**证明。** $\lambda=0$ 时，$Q_D(0)=-\kappa I$ 可逆。设 $Q_D(i\eta)u=0$，$\eta\ne0$、$u\in\mathbb C^2$ 非零。左乘 $u^*$，由 $u^*Ju$ 为纯虚数可知 $2i\eta\Omega\,u^*Ju$ 为实数；另一项中只有 $i\eta\,u^*Du$ 决定虚部。故 $u^*Du=0$，而半正定性推出 $Du=0$。若 $D$ 正定，不可能有非零 $u$。若 $D$ 非零但非正定，它在二维只能有秩一；其核由一个实向量 $v$ 张成，所以 $u=cv$ 对某个 $c\in\mathbb C$ 成立。于是 $u^*Ju=|c|^2v^{\mathsf T}Jv=0$。左乘后的实部只剩 $-(\eta^2+\kappa)|u|^2$，也不可能为零。

**定理 24.3（单方向耗能也产生不稳定）。** 对每个非零实对称半正定 $D$，(24.4) 的特征四次式恰有两根在右半平面、两根在左半平面，按代数重数计。

**证明。** 将 $D$ 与 $dI$（任取 $d>0$）用线段 $D_s=(1-s)dI+sD$ 相连。该线段上每个矩阵都非零半正定，引理 24.2 排除任何根跨过虚轴。特征多项式随 $s$ 连续且首项系数一；在紧参数区间上各系数有界，根不能跑到无穷远。用多项式根关于系数的连续性，右半平面内根的数目沿线段保持不变。在 $s=0$ 时，实四次式由 (24.2) 及其共轭系数的二次式相乘得到；定理 24.1 说明各有一根实部为正、一根为负，故四次式的计数是二与二。到 $s=1$ 保持相同。

这里的证明只涉及二维反恢复力 $-\kappa I$、反对称陀螺耦合与被动半正定阻尼。换成正定的恢复势、其他维数或不同形式的耗散，不可仅凭“有阻尼”作出相同结论。

## 24.3 方向不同，首阶增长只看阻尼迹

**命题 24.4（小阻尼的首阶漂移）。** 在 $\Omega^2>\kappa$ 时，把 (24.4) 中的阻尼写成 $\varepsilon D$。从 $\lambda(0)=-i\omega_\pm$ 出发的根满足
$$
 \left.\frac{d\lambda}{d\varepsilon}\right|_{\varepsilon=0}
    =\frac{\operatorname{tr}D}{4}\,
          \frac{\omega_\pm}{\Omega-\omega_\pm}.
 \tag{24.6}
$$
因此只要 $D$ 非零半正定，慢模的实部在一阶就向右移；该首阶结果仅依赖两方向阻尼之和。

**证明。** 在 (24.5) 中，$\operatorname{tr}D$ 换成 $\varepsilon\,\operatorname{tr}D$，$\det D$ 换成 $\varepsilon^2\det D$。无阻尼的四根为 $\pm i\omega_\pm$，互异，因此可在每个根处隐式求导。对 $\lambda=-i\omega_\pm$，有 $\lambda^2-\kappa=-2\Omega\omega_\pm$，于是
$$
 \partial_\varepsilon p=(\operatorname{tr}D)\lambda(\lambda^2-\kappa),\qquad
 \partial_\lambda p=4\lambda(\lambda^2-\kappa)+8\Omega^2\lambda
                   =8\Omega\lambda(\Omega-\omega_\pm)
$$
（这里 $p=\det Q_{\varepsilon D}$，偏导在 $\varepsilon=0$ 求值）。取负比值得 (24.6)。相同迹的阻尼具有相同的一阶位移，但不能由此宣称它们在二阶和更高阶也相同。

## 24.4 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 取 $\Omega=3,\kappa=5$，分别写出各向同性小阻尼 $d$ 下两个根到一阶的形式。哪个根对应发散的慢圆？

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 改取 $\Omega^2=\kappa$，仍用各向同性阻尼。直接算二次方程的判别式，求 $d\downarrow0$ 时增长根的实部首阶。它为何不是 $d$ 的一次量？

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 令 $D=\operatorname{diag}(d_1,d_2)$，其中 $d_i\ge0$ 且不全为零。直接由二阶系统写出特征四次式，并计算其实部的总和。解释这个总和为负为什么不妨碍有两根实部正。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 把 (24.4) 的反恢复项 $-\kappa q$ 改成普通的恢复力项 $+kq$，$k>0$，并假定 $D$ 正定。用正定能量说明所有特征根都在左半平面，不必求四次方程的全部根。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 设 $\Omega^2>\kappa$。比较 $D_1=\operatorname{diag}(2,0)$、$D_2=I$ 的小阻尼 $\varepsilon D_i$ 在慢模处的首阶漂移，并用 (24.5) 推断两种系统在有限 $\varepsilon>0$ 时四根的集合是否完全相同。

</div>

[查看习题解答](SOLUTIONS.md#第二十四章)
