# 第三十章　把环形区域的孔往边上挪，容量为什么会变大

上一章的标准圆环有一个明确的调和电位：对数半径从外圈的零走到内圈的一。若把内圆挪向一边，原来的对数半径不再满足内边界值，内外半径也没有告诉我们哪处离得最近。但平面 Dirichlet 能量有一条特殊性质：共形改变坐标时，梯度和面积的缩放恰好抵消。于是可以先把两条偏心圆送回同心，再读出容量；最后还可以直接算出逼近相切时的发散系数，而不只是知道容量会变大。

## 30.1　平面 Dirichlet 能量怎样跟随共形映射

对有两条光滑边界的平面域 $\Omega$，在两圈分别给定 $0,1$，记调和解为 $u$、容量为
$$
\mathcal C(\Omega)=\int_\Omega |\nabla u|^2\,dA .
$$
它也是所有具有同样边界迹的 $H^1$ 函数的最小 Dirichlet 能量；用 $u+v$ 展开能量，交叉项由调和性和 $v$ 的零边界值消失。上章的 (29.3) 正是单孔时同一个量。

**命题 30.1（平面共形不变性）。** 设 $\Phi:\overline\Omega\to\overline{\widetilde\Omega}$ 为光滑共形微分同胚，按对应边界赋相同的 $0,1$，则 $\mathcal C(\Omega)=\mathcal C(\widetilde\Omega)$。若交换两圈的标签，容量也不变。

**证明。** 写 $D\Phi=sO$，其中 $s>0$，$O$ 是正交矩阵（反共形时也可）。对函数 $v$，$\nabla(v\circ\Phi)=(D\Phi)^{\mathsf T}(\nabla v)\circ\Phi$，所以它的平方范数乘 $s^2$；变量替换的绝对 Jacobian 正好也是 $s^2$。于是两域的 Dirichlet 能量通过拉回一一对应，取最小值得容量相等。交换标签则改 $u$ 为 $1-u$，不改能量。这里消掉的幂次依赖维数二，不能给任意维数的 Dirichlet 容量直接沿用。证毕。

故一旦把 $\Omega$ 送到圆环 $r_-<|w|<r_+$，上章的积分给 $\mathcal C=2\pi/\ell$，其中 $\ell=\log(r_+/r_-)$。此处 $\ell$ 是对数半径比；若另把共形模数定义成 $\ell/(2\pi)$，容量就是该模数的倒数，常数不能混用。

## 30.2　两个实点把两条偏心圆变成同心

摆成外圆心为零、半径 $R$，内圆心为实数 $d>0$、半径 $a$，且 $d+a<R$。我们找两个实数 $\alpha<\beta$，让它们分别关于两圆互为反演点：
$$
\alpha\beta=R^2,\qquad (\alpha-d)(\beta-d)=a^2 .
\tag{30.1}
$$
相减给 $\alpha+\beta=(R^2+d^2-a^2)/d$。因为
$$
\frac{R^2+d^2-a^2}{d}-2R=\frac{(R-d)^2-a^2}{d}>0 ,
$$
这个和大于 $2R$，所以二次方程有两个不同正根，且 $\alpha<R<\beta$。再由 $\beta-d>a$ 和第二式，$0<\alpha-d=a^2/(\beta-d)<a$，即零点在内圆内、极点在外圆外。

取 $\Phi(z)=(z-\alpha)/(z-\beta)$。若实心圆的中心为 $c$、半径为 $s$，且 $(\alpha-c)(\beta-c)=s^2$、$\beta-c>0$，则在圆周上
$$
|z-\alpha|^2=\frac{\alpha-c}{\beta-c}|z-\beta|^2 .
$$
展开两边，含 $\operatorname{Re}(z-c)$ 的项消失，而余下正比于 $|z-c|^2-s^2$，所以等式成立。于是偏心圆的外、内边分别变成同心圆，半径可写
$$
r_+=\frac{\alpha}{R},\qquad r_-=\frac{\alpha-d}{a}.
$$
因 $\frac{\alpha-d}{\beta-d}<\frac{\alpha}{\beta}$，有 $r_-<r_+$。 Möbius 映射在外盘内无极点，零点在小盘内；两个盘分别去到相应的圆盘而非外部，故原域确实一一变成两圈之间的环形区域。

## 30.3　只用半径与圆心距离写出结果

**定理 30.2（偏心圆环容量）。** 对 $0\le d<R-a$，
$$
\mathcal C(d)=
\frac{2\pi}{
\operatorname{arcosh}\!\left(\frac{R^2+a^2-d^2}{2Ra}\right)}.
\tag{30.2}
$$
当 $0<d<R-a$ 时容量严格增加。若 $\varepsilon=R-a-d\downarrow0$，则
$$
\mathcal C(d)\sim \pi\sqrt{\frac{2Ra}{(R-a)\varepsilon}}.
\tag{30.3}
$$

**证明。** 对 $d>0$，由前节，
$e^\ell=\alpha a/[R(\alpha-d)]$。把 $e^\ell$ 与 $e^{-\ell}$ 通分，再用 (30.1) 消去平方，可得
$$
e^\ell+e^{-\ell}
=\frac{\alpha(\beta-d)+\beta(\alpha-d)}{Ra}
=\frac{R^2+a^2-d^2}{Ra}.
$$
由 $\ell>0$ 得 (30.2)；$d=0$ 时其 $\operatorname{arcosh}$ 等于 $\log(R/a)$，也与同心积分一致。随 $d>0$ 增加，$\cosh\ell$ 严格减小，故 $\ell$ 变小、容量变大。最后，
$\cosh\ell-1=\varepsilon(R-a)/(Ra)-\varepsilon^2/(2Ra)$；用 $\cosh\ell-1\sim\ell^2/2$ 取反，得到 (30.3)。证毕。

精确电位也是可检查的：$u(z)=\log(r_+/|\Phi(z)|)/\ell$，两圈分别读到 $0,1$。从零点和极点取对数获得调和函数这一点有赖于它们都不在实际环域内，否则会引入不属于边界问题的内部源。下一章不依赖圆形，也能用一段窄缝的局部几何得到同样的平方根发散。

## 习题

<div data-mb-exercise="ch30-ex01" data-mb-answer="ch30-ex01-answer">

**练习 30.1。** 取 $R=3,a=1,d=1$。求反演点 $\alpha,\beta$、对数半径比 $\ell$ 和容量，检查两个反演点分别落在何处。

</div>

<div data-mb-exercise="ch30-ex02" data-mb-answer="ch30-ex02-answer">

**练习 30.2。** 用 (30.2) 给小偏心量 $d$ 的容量展开到 $d^2$。解释为什么把孔稍微往左或往右挪时，没有关于位移的一次项。

</div>

<div data-mb-exercise="ch30-ex03" data-mb-answer="ch30-ex03-answer">

**练习 30.3。** 在 $d>0$ 时对 (30.2) 求导，算出 $\mathcal C'(d)$，并从窄隙参数 $\varepsilon$ 求它的领先发散项。

</div>

<div data-mb-exercise="ch30-ex04" data-mb-answer="ch30-ex04-answer">

**练习 30.4。** 沿用 $\alpha,\beta$ 的设定，直接验证精确电位的调和性和边界迹；再通过对一个同心圆的通量计算，独立写出这份容量。

</div>

<div data-mb-exercise="ch30-ex05" data-mb-answer="ch30-ex05-answer">

**练习 30.5。** 在同心圆环 $r_-<|z|<r_+$ 上作反演 $w=1/z$。两圈哪一圈变成内圈？分别用共形能量和对数半径比核对容量为何不变。

</div>
