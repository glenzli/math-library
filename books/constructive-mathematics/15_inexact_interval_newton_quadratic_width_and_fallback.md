# 第十五章　带误差的区间 Newton 法，什么时候真的按平方缩小

只要斜率不接近零，前一章的区间证书就不会漏掉根；但它并没有说每一步都能明显变窄。如果函数值读数本身太粗，区间除法会忠实地保留这份不确定性。本章用导数的 Lipschitz 界和两种不同精度的读数证明：一旦区间足够小，下一步宽度至多是原半径的平方乘一个已知常数；在那之前仍有一个只用有理比较的后备步骤。

## 15.1 给导数与函数值分别安排精度

已知初始有理区间 $J_0$ 含唯一零点 $x_*$，并有正有理界
$$
0<d_0\le f'(x)\le d_1,\qquad |f'(x)-f'(y)|\le L|x-y|
\quad (x,y\in J_0).
$$
此处假定导数连续，积分公式给出相应割线界。对任一仍含根的子区间 $J=[m-r,m+r]$，$m,r$ 为有理，$r>0$。设在中点的有理读数 $\widehat f,\widehat d$ 分别在绝对误差 $\epsilon,\eta$ 内，即 $|\widehat f-f(m)|\le\epsilon$、$|\widehat d-f'(m)|\le\eta$。取
$$
F=[\widehat f-\epsilon,\widehat f+\epsilon],\qquad
D=[\,\widehat d-\eta-Lr,\widehat d+\eta+Lr\,]\cap[d_0,d_1].
$$
由于导数 Lipschitz，$D$ 包含 $J$ 上的所有导数值；因此也包含全部割线斜率。可以放心用新证书 $J_{\rm new}=J\cap(m-F/D)$ 缩小根的包围；交集非空，由已知根存在保证。

## 15.2 为什么函数值需要比导数读得更细

**宽度估计。** 若 $D$ 是正区间且下端至少 $d_0$，则
$$
\operatorname{diam}(m-F/D)
 \le \frac{\operatorname{diam}F}{d_0}
  +\frac{\sup_{w\in F}|w|\,\operatorname{diam}D}{d_0^2}.
\tag{15.1}
$$
特别地，若 $r\le1$，且 $\epsilon\le r^2$、$\eta\le r$，则
$$
\operatorname{diam}J_{\rm new}\le C r^2,\qquad
C=\frac2{d_0}+
  \frac{2(d_1+2)(L+1)}{d_0^2}.
\tag{15.2}
$$

**证明。** 对 $w,\tilde w\in F$、$d,\tilde d\in D$，分开估计
$$
\left|\frac{w}{d}-\frac{\tilde w}{\tilde d}\right|
\le\frac{|w-\tilde w|}{d_0}
 +\frac{|\tilde w|\,|d-\tilde d|}{d_0^2}.
$$
取上确界不改变给定区间的端点计算，故给 (15.1)。因为根距离中点至多为 $r$，$|f(m)|\le d_1r$；对 $w\in F$，$|w|\le d_1 r+2\epsilon$。此外 $\operatorname{diam}F=2\epsilon$，$\operatorname{diam}D\le2(\eta+Lr)$。按所给精度代入，并用 $r^2\le r$，即得 (15.2)。与 $J$ 取交只会进一步减小宽度。

第一项直接继承函数值读数的误差，所以它也须是二阶小量。导数误差却被一个中点残差相乘，该残差本身已是一阶小量；因此导数读到一阶精度就够了。

## 15.3 先二分，再进入平方收缩区间

**有理后备步骤。** 在已知含根的区间 $[m-r,m+r]$ 中，只要 $|\widehat f-f(m)|\le d_0r/8$，就可用有理数 $\widehat f$ 保证把半径减半。

**证明。** 若 $\widehat f>d_0r/4$，真实 $f(m)>0$，根在左半；若 $\widehat f<-d_0r/4$，真实 $f(m)<0$，根在右半。其余情况有 $|f(m)|\le3d_0r/8$，由斜率下界知 $|m-x_*|\le3r/8$，可以取以 $m$ 为中心、半径 $r/2$ 的中间区间。每一种比较都是有理的，不需判断 $f(m)$ 恰等于零与否。

因此从任何初始包围出发，重复后备步直到 $r\le\min(1,1/C)$，总能进入 (15.2) 的使用区间。随后新半径至多为 $Cr^2/2\le r/2$，因而精度条件可以随新半径重复，平方缩小持续有效。若某次新区间宽度已经为零，就直接得到了根；否则依此可把根包围到任意预先指定的宽度。这是关于可验证区间的收敛率，不依赖某条浮点 Newton 轨迹的运气。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 对 $f(x)=x^2-2$ 在 $[7/5,3/2]$ 使用精确中点值及导数包围。算出中点、Newton 区间及它的宽度。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 若 $d_0=2,d_1=4,L=2$，取半径 $r=1/1000$，且 $\epsilon\le r^2,\eta\le r$，求 (15.2) 的常数及新半径的保证值。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 即使导数读数精确，函数值若只能以绝对误差 $r$ 给出，为何不保证 Newton 区间平方缩小？给一个斜率恰为一的例子。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 对 $f(x)=x-1/10$、初始 $[-1,1]$、$d_0=1$，假设每步中点读值恰好等于真值。连续应用第 15.3 节的后备步骤三次，写出各个新区间以及采用了哪一支。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 给定已含根的区间和斜率下界 $d_0=3$，某中点的函数值包围为 $[-2/1000,3/1000]$。不计算任何导数上界，求一个以该中点为中心的根距离证书。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
