# 第三十章　球形晶粒可以保持圆，却留不住原来的大小

在一个温度恒定的广阔液体里，一颗球形晶粒可能恰好不长不缩。给它一点形状起伏，曲率大的部位会被磨平；但如果只是把半径稍稍增大，晶粒反而可能继续长大。前一章把平面上的起伏拆成正弦波，这一次要把球面上的起伏拆成球谐函数。最有用的区分是三件事：平均半径的变化、球心的平移、球形被真正拉歪。最后再把恒温液体换成绝热外壁，看看为什么原本不稳定的半径模式会消失。

## 30.1　球的平衡半径从哪来

延续 (29.1) 的单侧准静态模型，液体为三维球外区域，远处 $u\to u_\infty$。正的 $V_n$ 指向液侧，曲率取两个主曲率之和。球半径为 $R(t)$ 时，$H=2/R$，因此温度剖面及半径速度为
$$
 u_0(r)=u_\infty+\left(-\frac{2\gamma}{R}-u_\infty\right)\frac Rr,
 \qquad R'=\frac{M}{R}\left(-\frac{2\gamma}{R}-u_\infty\right).
\tag{30.1}
$$
径向调和场是常数加 $1/r$；在 $r=R$ 处应用曲率温度和潜热通量条件，就得到上述两式。若远处过冷，记 $\theta=-u_\infty>0$，平衡半径 $R_c=2\gamma/\theta$。$R<R_c$ 时界面温度比远处还低，热反而流向界面，晶粒缩小；$R>R_c$ 时方向相反。非零平衡半径的存在不代表它对同样为球的邻近解稳定。

## 30.2　球上的曲率线性化

设新界面参数化为 $X(\omega)=(R+\varepsilon f(\omega))\omega$，$\omega\in S^2$，$\Delta_{S^2}$ 取非正谱约定。以 $\hat g$ 记单位球面的度量。计算一阶曲率有一个简便方法：两个切向量的内积给出界面的度量 $g_{ij}=(R^2+2\varepsilon R f)\hat g_{ij}+O(\varepsilon^2)$；单位法向一阶项为 $\boldsymbol n=\omega-\varepsilon\hat\nabla f/R+O(\varepsilon^2)$。按 $b_{ij}=-\boldsymbol n\cdot\partial_i\partial_j X$ 定义的第二基本形式为
$$
  b_{ij}=R\hat g_{ij}+\varepsilon\bigl(f\hat g_{ij}
                           -\hat\nabla_i\hat\nabla_j f\bigr)
                 +O(\varepsilon^2).
$$
这里切向坐标的联络项和法向变化产生的切向项合在一起，得到协变 Hessian。在一点取单位球的测地坐标，联络项为零，直接用 $\partial_i\partial_j\omega=-\hat g_{ij}\omega$ 即可验证。将度量逆矩阵与 $b$ 缩并，得到
$$
 H=\frac2R-\frac{\varepsilon}{R^2}(\Delta_{S^2}+2)f+O(\varepsilon^2).
\tag{30.2}
$$
常数 $f$ 时，它正是 $2/(R+\varepsilon f)$ 的展开；$f=a\cdot\omega$ 时，$-\Delta_{S^2}f=2f$，曲率一阶不变，正对应一个小平移。这两项可用来核对公式的符号和常数。

## 30.3　增长的球也可能磨掉相对形变

**命题 30.1（球外液体中的形态模态）。** 在任意光滑球形基准解 $R(t)>0$ 上，记 $f_{\ell m}$ 为径向位移的 $\ell$ 阶球谐系数。固定远处温度时，一阶演化满足
$$
 \frac{d f_{\ell m}}{dt}
  =\left[(\ell-1)\frac{R'}R
       -\frac{M\gamma}{R^3}(\ell+1)(\ell-1)(\ell+2)\right] f_{\ell m}.
\tag{30.3}
$$
方括号是瞬时速率，随 $R(t)$ 变化；无须把它当常系数来解方程。

**证明。** 令 $G=u_0'(R)=-R'/M$，从 $1/r$ 剖面另有 $u_0''(R)=-2G/R$。先取单个球谐函数 $Y_{\ell m}$，满足 $-\Delta_{S^2}Y_{\ell m}=\ell(\ell+1)Y_{\ell m}$；把 $C_\ell=\ell(\ell+1)-2=(\ell-1)(\ell+2)$ 代入 (30.2)。在实际位移后的边界展开温度，固定坐标温度的一阶项 $w_{\ell m}$ 满足
$$
   w_{\ell m}(R)=-\left(G+\frac{\gamma C_\ell}{R^2}\right)f_{\ell m}.
$$
随 $r$ 衰减的球谐调和延拓为 $w_{\ell m}(r)=w_{\ell m}(R)(R/r)^{\ell+1}$，所以其法向导数为 $-(\ell+1)w_{\ell m}(R)/R$。速度展开时还要加入基准热流在移位后的变化，恰是 $u_0''(R)f_{\ell m}$；法向本身的一阶变化是切向的，不和径向基准温度梯度相乘。于是
$$
 f'_{\ell m}=-M\left[-\frac{2G}{R}f_{\ell m}
                          -\frac{\ell+1}{R}w_{\ell m}(R)\right],
$$
代入边界值和 $G=-R'/M$ 得 (30.3)。

在 $R=R_c$ 的平衡球上，$\ell=0$ 的速率为 $2M\gamma/R^3>0$，$\ell=1$ 为零，所有 $\ell\ge2$ 都衰减。前一个是均匀大小的失稳，中间的是平移，不能把它们都说成球面变皱。

若基准球本身长大，要区分 $f_{\ell m}$ 和相对形变 $f_{\ell m}/R$；后者的速率还要减去 $R'/R$。例如 $\ell=2$ 的相对形变始终以速率 $-12M\gamma/R^3$ 衰减。绝对位移在 $\theta R>14\gamma$ 时才开始增长，这相当于 $R>7R_c$。由 (30.1) 和 (30.3)，一般的 $\ell\ge2$ 对绝对位移的增长阈值是 $\theta R>\gamma[2+(\ell+1)(\ell+2)]$，故 $\ell=2$ 是最先增长的形状阶。这个量级与 [Mullins 和 Sekerka 的球形颗粒形态分析](https://doi.org/10.1063/1.1702607) 中的经典分界一致；这里的结论特指当前的单侧调和模型及绝对位移。

## 30.4　绝热外壁中，平均半径不再是增长模式

**命题 30.2（封闭液体的体积与面积）。** 若外壁固定且绝热，即外法向导数为零，任何光滑单侧准静态演化都满足
$$
 \frac{d|\Omega_s|}{dt}=0,\qquad
 \frac{d|\Gamma|}{dt}
   =-\frac M\gamma\int_{\Omega_\ell}|\nabla u|^2\,dx ,
\tag{30.4}
$$
其中 $\Omega_s,\Omega_\ell$ 分别为固、液区域。这里不再固定远场温度。

**证明。** 体积导数等于 $\int_\Gamma V_n$，而热流积分 $\int_\Gamma\partial_{\boldsymbol n}u$ 由液区散度定理等于零，因为液体内侧边界的外法向是 $-\boldsymbol n$、外壁无流且 $\Delta u=0$。面积一阶变化为 $\int_\Gamma H V_n$；代入 $u=-\gamma H$ 和 $V_n=-M\partial_{\boldsymbol n}u$ 后得到 $(M/\gamma)\int_\Gamma u\partial_{\boldsymbol n}u$。对液区做 Green 公式，绝热壁项为零，内侧法向的负号使该式等于 (30.4) 中的负能量。

若绝热外壁也是球面，设其半径为 $B>R$。基准温度恒为 $-2\gamma/R$，任意 $R<B$ 都给出一个平衡。对 $\ell\ge1$ 的模式，外液温度用 $a r^\ell+b r^{-\ell-1}$ 表示，壁上零导数要求 $b=\ell B^{2\ell+1}a/(\ell+1)$。所以内球处的调和通量因子为
$$
 -\frac{w_{\ell m}'(R)}{w_{\ell m}(R)}
 =\frac{\ell+1}{R}\,
   \frac{1-(R/B)^{2\ell+1}}
        {1+\frac{\ell+1}{\ell}(R/B)^{2\ell+1}}\quad(\ell\ge1).
\tag{30.5}
$$
这个表达式按边界数据的线性响应理解，不要求它们非零。它是正的，乘以 $-M\gamma C_\ell/R^2$ 即得到该模式的速率。$\ell=0$ 的绝热解是常数，热流为零；固定体积的一阶约束又去掉了常数径向扰动。$\ell=1$ 的 $C_1=0$，仍是平移自由度。关闭热库并没有关掉打磨形状的热流，却关掉了改变总体积的热流。此处只计算同心球壳中的线性化；关于非线性近球收敛，可参阅 [Escher 和 Simonett 的研究](https://doi.org/10.1006/jdeq.1997.3373)。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　只改半径会发生什么。** 在固定 $u_\infty=-\theta<0$ 的液体中重新推导 (30.1)，并直接对右边取导数，核对 $R_c$ 的径向线性化系数和 (30.3) 的 $\ell=0$ 项。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　球心平移为什么不改变线性曲率。** 将一颗半径 $R$ 的球平移 $\varepsilon a$，用原球心发出的射线写出新边界的径向函数的一阶项，并代入 (30.2)。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　大球的绝对凸起会增长，相对凸起呢。** 求 $\ell=2$ 的绝对增长阈值与相对振幅速率。计算 $R=8R_c$ 时这两种速率（用 $M\gamma/R^3$ 为单位），并解释它们并不矛盾。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　绝热球壁把哪一项变成零。** 对同心薄壳 $R<r<B$ 重做调和延拓，推出 (30.5)。再单独解 $\ell=0$ 的方程。取 $B=2R,\ell=2$，求通量因子相对于无界液体的比值。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　守恒不意味着热流处处为零。** 在绝热外壁中设固液界面光滑，液区连通。由 (30.4) 证明体积不变而面积严格减小，除非温度恒定；并证明若温度恒定，则界面瞬时不动，且各点曲率相同。

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
