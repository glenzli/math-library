# 第十五章　把起步方向放大，能得到一块完整的切空间吗

在平面内，把一点附近放大仍是平面；在三脚树的分叉点附近，同样的操作却留下三根射线，而不是一张可做向量加法的平面。上一章已经将距离的首阶变化写成径长和夹角的函数。现在按这份函数定义长度，再补上越来越接近、但原来没有对应短测地段的方向。最难的一步不是写出余弦式，而是确认在新空间里取中点不会掉出去，并且这些中点还服从原来的曲率比较。

## 15.1　切锥的距离，以及怎样把原点附近映进去

固定 $\operatorname{CAT}(0)$ 空间 $X$ 中的 $p$。把从 $p$ 发出的单位速测地段按零角识别，得可实现方向空间 $\Sigma^0_pX$，方向间距取 Alexandrov 角。命题 14.2 说明这确为度量。定义未完备的锥 $C^0_pX$：一个点写成 $(r,\xi)$，径长 $r>0$，方向 $\xi\in\Sigma^0_pX$；所有 $r=0$ 的点识别成一个锥顶 $o$。若 $X$ 只有 $p$，锥只有锥顶。对两个正径长点取
$$
d_C((r,\xi),(s,\eta))^2=r^2+s^2-2rs\cos\angle(\xi,\eta),
\tag{15.1}
$$
距锥顶即为径长。式（14.2）表明这是在代表方向上以小尺度 $\epsilon$ 走出 $\epsilon r,\epsilon s$ 后，把原距离除以 $\epsilon$ 的极限。所以三角不等式从 $X$ 逐项取极限得到；再用
$$
d_C^2=(r-s)^2+4rs\sin^2\!\bigl(\angle(\xi,\eta)/2\bigr)
$$
可知，距离为零恰当锥点相同。将这个度量空间完备化，记为 $T_pX$。

具体说，当 $d_C$ 下的 Cauchy 列有径长极限 $r=0$ 时，它趋于锥顶；若 $r>0$，上面的公式迫使方向本身在角度量下为 Cauchy 列。反之，径长与方向分别收敛则锥距离收敛。这证明 $T_pX$ 也可看成用**方向空间的完备化**代入（15.1）得到的锥。径长乘 $a\ge0$ 的映射记为 $v\mapsto a v$；它将距离乘 $a$，故从未完备部分唯一延到整个切锥（$a=0$ 时恒为锥顶）。

定义 $\log_p:X\to T_pX$：对 $x\ne p$，取径长 $d(p,x)$ 和从 $p$ 到 $x$ 的测地段方向，且令 $\log_p(p)=o$。由命题 14.1，极限角不超过完整三角形 $p,x,y$ 的比较角；固定两径长后，（15.1）随角增大而增大。因此
$$
d_C(\log_p x,\log_p y)\le d(x,y).
\tag{15.2}
$$
若 $\delta_a^p(x)$ 是从 $p$ 到 $x$ 的测地段上比例 $a\in[0,1]$ 的点，则 $\log_p(\delta_a^p(x))=a\log_p x$。这里的缩放只沿同一条路，不说所有方向都可以无限延长。

## 15.2　切锥的中点来自一列可控的原中点

**定理 15.1。** 对任意 $\operatorname{CAT}(0)$ 空间 $X$，上述 $T_pX$ 本身是完备 $\operatorname{CAT}(0)$ 空间。

**证明。** 先取有限径长、可实现方向的 $v,w\in C^0_pX$。在代表测地段上取距 $p$ 分别为 $\epsilon$ 倍相应径长的点 $x_\epsilon,y_\epsilon$，若有锥顶便取 $p$。记 $m_\epsilon$ 为两点中点，置
$$
D_\epsilon=\epsilon^{-1}d(x_\epsilon,y_\epsilon),\qquad
b_\epsilon=\epsilon^{-1}\log_p(m_\epsilon).
$$
式（14.2）说明 $D_\epsilon\to d_C(v,w)$。要证明 $b_\epsilon$ 收敛，不能只知道它到两端都差不多半程；这里还需要对不同缩放的中点作比较。

给 $0<\delta\le\epsilon$，将 $m_\epsilon$ 沿它到 $p$ 的段缩为比例 $\delta/\epsilon$，所得点记为 $\widetilde m$。同样缩放 $x_\epsilon,y_\epsilon$ 就得到 $x_\delta,y_\delta$。由第十二章同起点测地段的收缩（12.3），$\widetilde m$ 到这两点的距离都至多为 $(\delta/\epsilon)d(x_\epsilon,y_\epsilon)/2$。对 $x_\delta,y_\delta$ 的中点 $m_\delta$ 用（12.1），得到
$$
\frac{d(\widetilde m,m_\delta)^2}{\delta^2}
\le\frac{D_\epsilon^2-D_\delta^2}{4}.
\tag{15.3}
$$
而 $\delta^{-1}\log_p(\widetilde m)=b_\epsilon$，由（15.2）左边控制 $d_C(b_\epsilon,b_\delta)^2$。右端随两尺度趋零时趋于零，故 $b_\epsilon$ 是 Cauchy 族，极限 $b$ 在 $T_pX$ 中存在。

对任意 $z\in C^0_pX$，取同一尺度的代表点 $z_\epsilon$，先对 $m_\epsilon,z_\epsilon$ 用（12.1），再用（15.2）得到
$$
d_C(z,b_\epsilon)^2
\le\frac{d(z_\epsilon,x_\epsilon)^2+d(z_\epsilon,y_\epsilon)^2}{2\epsilon^2}
-\frac{D_\epsilon^2}{4}.
$$
用（14.2）取极限，并由稠密性推广到任意 $z\in T_pX$，就得到切锥的中点平方比较
$$
d_C(z,b)^2\le \tfrac12 d_C(z,v)^2+\tfrac12 d_C(z,w)^2-\tfrac14 d_C(v,w)^2.
\tag{15.4}
$$
代入 $z=v,w$ 可见两距离均至多半程；由三角不等式它们必等于半程，故 $b$ 是实际中点。

若 $v,w$ 来自完成后新增的方向，以 $v_j,w_j\in C^0_pX$ 逼近，并取上面构造的中点 $b_j$。在第 $j$ 对端点的（15.4）里令 $z=b_k$，再将 $d_C(b_k,v_j)$ 由 $d_C(b_k,v_k)+d_C(v_k,v_j)$ 控制、另一端也一样。两端的半程极限均为 $d_C(v,w)/2$，因此右端在 $j,k\to\infty$ 时趋零，$b_j$ 收敛；将其极限代回（15.4）便是新端点的中点比较。

最后用这些真中点反复二分。相邻的二进点距离是相应比例乘全长，端点间距离等于这一列相邻距离的和；三角不等式迫使任意两个二进点间也满足同一比例。完备性允许填入所有参数点，得到测地段。由第十二章中点比较与三角比较的等价性，$T_pX$ 是 $\operatorname{CAT}(0)$。$\square$

这个论证使用的是单个点上测地段的角与距离；没有假定倍放邻域在 Gromov–Hausdorff 意义下收敛，也没有把锥假定成平坦向量空间。有关一般空间的比较几何背景，见 [Bridson–Haefliger](https://link.springer.com/book/10.1007/978-3-662-12494-9) 与 [Alexander、Kapovitch、Petrunin 的作者稿](https://www.math.utoronto.ca/vtk/Alexandrov.pdf#page=182)。

## 15.3　哪些方向会被合并，哪些必须补进来

在树的分叉点，不同枝的角是 $\pi$，所以两条不同射线上的点距为径长之和。同一枝上则是径长差的绝对值。反之，若基点在枝的中途，绕过一个尚未到达的分叉之后才分开的两段，初始角可能为零，切锥并不记住它们后来怎么分开。

在欧氏平面闭凸集 $y\ge x^2$ 的原点，所有严格朝上的单位方向都可走一小段直线；水平单位方向不能从原点沿直线走出任何正距离仍留在该集。但朝上方向可以趋于水平。故完成后切锥是闭的上半平面。这便说明，切锥里存在一种方向，并不总保证原空间有实现它的非平凡测地段。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**15.1** 在欧氏闭象限 $x,y\ge0$ 中，分别取原点、点 $(1,0)$ 及点 $(1,1)$ 为基点，描述各自的切锥并说明度量为何是所列欧氏度量。

</div>

<div data-mb-exercise="ch15-ex02">

**15.2** 一个有 $m\ge3$ 根枝的有限星形树，每根长正值。以共同端点为基点，直接用角公式求切锥；说明不同两根射线之间的测地段怎样走。

</div>

<div data-mb-exercise="ch15-ex03">

**15.3** 对 $X=\{(x,y):y\ge x^2\}$ 与 $p=(0,0)$，写出一个由可实现方向组成但在其中没有极限的 Cauchy 列。说明 $\log_p$ 在这个例子里映到切锥的哪一部分。

</div>

<div data-mb-exercise="ch15-ex04">

**15.4** 从三脚树某枝上的 $p$ 出发，距分叉点 $a>0$；其它两枝上各取到分叉点距离 $b>0$ 的点 $q_1,q_2$。求 $d(q_1,q_2)$ 与 $d_C(\log_p q_1,\log_p q_2)$。同速走到长度 $\epsilon$ 时的归一化距离随 $\epsilon\in(0,a+b]$ 怎样变化？

</div>

<div data-mb-exercise="ch15-ex05">

**15.5** 对两个 $\operatorname{CAT}(0)$ 空间 $X,Y$，乘积用平方和度量。证明 $T_{(p,q)}(X\times Y)$ 与 $T_pX\times T_qY$ 在同样的平方和度量下自然等距，允许一个因子方向为零。

</div>
