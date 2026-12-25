# 第三十章　周期已经缩到零，为什么软层里仍能留下一整段振动

如果一块材料由两种普通弹性层交替组成，周期越小，在固定频率下每一层走过的相位就越小。匀化因此有机会把它们用一套常数替代。现在把软层的刚度也跟着周期一起降，而且降到周期的平方量级，事情便不同了：软层虽然很薄，波速也同样变慢，穿过它的相位不一定消失。只保留常量系数会把这段振动连同频率间的通带和禁带一起抹掉。本章从一维传递矩阵把两层截然不同的极限算出来。

## 30.1　物理长度和层内波数要一起缩放

给一维周期介质的方程 $-(a_\varepsilon u_x)_x=\lambda u$，取每格物理长度为 $\varepsilon$、密度归一为一。用 $y=x/\varepsilon$ 作胞内坐标，规定软、硬两层在 $y$ 上长度为 $\ell_s,\ell_h>0$，$\ell_s+\ell_h=1$，且刚度分别为 $\varepsilon^2 a_s$ 和 $a_h$，$a_s,a_h>0$ 固定。换坐标后为
$$
 -(b_\varepsilon(y)v_y)_y=\lambda v,\qquad v(y)=u(\varepsilon y),\qquad
 b_\varepsilon=\begin{cases}
 a_s,&\text{软层},\\
 a_h/\varepsilon^2,&\text{硬层}.
 \end{cases}
 \tag{30.1}
$$
这里采用状态 $(v,F)$，$F=b_\varepsilon v_y$ 是**重标度后的**通量，对比物理通量 $a_\varepsilon u_x$，两者关系为 $F=(a_\varepsilon u_x)/\varepsilon$。界面连续的是 $v,F$ 两项；在没有点源的弱方程中将通量积分跨过界面即可看到第二项的连续性。按现有理论语言，这属于临界对比；更一般的一维谱结果可参见[一维周期高对比谱分析](https://doi.org/10.1137/130947106)。

从长度为 $\ell$、系数为 $b>0$ 的一端到另一端，记 $\theta=\ell\sqrt{\lambda/b}$，则
$$
 {\cal M}(b,\ell,\lambda)=
 \begin{pmatrix}
   \cos\theta & (\sqrt{b\lambda})^{-1}\sin\theta\\
   -\sqrt{b\lambda}\sin\theta & \cos\theta
 \end{pmatrix}.
 \tag{30.2}
$$
由 $v_y=F/b$、$F_y=-\lambda v$ 可直接验证。$\lambda=0$ 时按连续极限取 $\begin{pmatrix}1&\ell/b\\0&1\end{pmatrix}$。每个矩阵的行列式均为一，故胞矩阵也如此。

## 30.2　软层保留相位，硬层留下惯性

记 $\alpha=\ell_s\sqrt{\lambda/a_s}$、$\beta_\varepsilon=\varepsilon\ell_h\sqrt{\lambda/a_h}$。从软层左端到下一胞的软层左端，胞矩阵为
$T_\varepsilon={\cal M}(a_h/\varepsilon^2,\ell_h,\lambda){\cal M}(a_s,\ell_s,\lambda)$。Bloch 角记为 $q$（每格相位），则格点状态周期性改变为乘 $e^{iq}$。矩阵的行列式为一，因此有判别式
$$
 \cos q=D_\varepsilon(\lambda)=\tfrac12\operatorname{tr}T_\varepsilon .
 \tag{30.3}
$$
对实 $\lambda\ge0$，存在实 $q$ 正好等价于 $|D_\varepsilon|\le1$。这就是在一维连续周期介质中选择实 Bloch 相位的谱带判据；在 $|D_\varepsilon|>1$ 的开区间，胞乘子是模长不等于一的互逆实数，因而没有这类实相位传播。

**定理 30.1（紧频率区间内的临界胞极限）。** 对任一固定有界的 $\lambda\ge0$ 区间，
$$
 {\cal M}(a_h/\varepsilon^2,\ell_h,\lambda)
   =\begin{pmatrix}1&0\\-\lambda\ell_h&1\end{pmatrix}
       +O(\varepsilon^2),
 \qquad
 D_\varepsilon(\lambda)=
 \cos\alpha-\frac{\ell_h}{2\ell_s}\alpha\sin\alpha
       +O(\varepsilon^2).
 \tag{30.4}
$$
在极限函数绝对值严格小于一的紧子区间，实际介质最终都在谱带内；绝对值严格大于一的紧子区间，最终都在谱隙内。

**证明。** 硬层的 $\beta_\varepsilon$ 在该频率区间一致为 $O(\varepsilon)$。取 (30.2) 的三角展开，硬层的位移变化项只到 $O(\varepsilon^2)$，而左下项是
$-\sqrt{(a_h/\varepsilon^2)\lambda}\sin\beta_\varepsilon=-\lambda\ell_h+O(\varepsilon^2)$。软层的 $\alpha$ 与 $\varepsilon$ 无关，矩阵及其在 $\lambda=0$ 的延拓在此区间一致有界。乘上硬层的极限矩阵再取半迹，得
$\cos\alpha-(\lambda\ell_h/(2\sqrt{a_s\lambda}))\sin\alpha$，就是 (30.4)。最后用严格带内、带外条件在相应紧集上的正距离和一致误差即可。$\square$

因此硬层不是拿掉：位移在它内部变成同一个值，但通量有一跳 $F_+-F_-=-\lambda\ell_h v$。这正是质量为 $\ell_h$ 的点质量在时间谐振时的力平衡。在保留的软弦上，$-\left(a_s v_y\right)_y=\lambda v$ 仍然有完整的传播相位。这里证明的是胞判别式及带内/带外得到的局部结论，并没有声称证明整个实线算子的预解式范数收敛；后者可以对照[严格的临界对比算子极限](https://doi.org/10.1007/s00220-016-2698-4)。

## 30.3　普通的常系数只在低相位窗口内有效

若还要求 $\alpha$ 小，则 (30.4) 的极限函数为
$$
 D(\lambda)=1-\frac{\ell_s}{2a_s}\lambda+O(\lambda^2).
$$
结合 $\cos q=1-q^2/2+O(q^4)$，最低那一支在 $q\to0$ 时给 $\lambda=(a_s/\ell_s)q^2+O(q^4)$。如果对固定 $\varepsilon$ 先取更长的物理波长（$q=\varepsilon k$，$k$ 为物理波数），习题会验证相应首项恰是普通一维调和平均。这与 (30.4) 保留下来的有限频率带隙不矛盾：同质化的低相位首项只观察到 $q=0$ 附近，并没有覆盖所有固定 $\lambda$。下一章看整体 $D(\lambda)$，逐一确定它的带和隙。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　为何要除以周期才看得到硬层。** 从 $v(y)=u(\varepsilon y)$ 核对 $F=(a_\varepsilon u_x)/\varepsilon$。若用物理通量作第二分量，固定 $\lambda>0$ 时软层传递矩阵的两个非对角项分别是什么 $\varepsilon$ 阶？

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　从胞矩阵读出原始判别式。** 不作 $\varepsilon\to0$ 近似，用 (30.2) 写出 $D_\varepsilon$ 关于 $\alpha,\beta_\varepsilon,a_s,a_h,\varepsilon$ 的精确公式，并核对更换两层的起始顺序不改变半迹。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　硬层近似还有哪三个二阶项。** 对固定 $\lambda$，将硬层矩阵的对角、右上、左下元都展开到 $\varepsilon^2$，写出 $\lambda=0$ 时的连续极限。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　从零频斜率找回调和平均。** 固定 $\varepsilon>0$，求 $D_\varepsilon'(0)$。将 $q=\varepsilon k$ 代入低 $q$ 色散，验证物理波数的 $k^2$ 首项系数就是 $(\ell_h/a_h+\ell_s/(\varepsilon^2a_s))^{-1}$。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　只改变软硬比例，可以让同一相位通或不通。** 固定 $\alpha=\pi/2$（各取使这个相位成立的相应 $\lambda$）。比较 $(\ell_s,\ell_h)=(1/2,1/2)$ 与 $(1/3,2/3)$ 时的带内、带外判断。为什么它们对足够小的 $\varepsilon$ 仍成立？

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
