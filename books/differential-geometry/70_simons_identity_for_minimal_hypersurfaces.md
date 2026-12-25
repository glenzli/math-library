# 第七十章　平均曲率为零时，第二基本形式还能怎样变化

极小性只要求各主曲率的和为零，允许正、负曲率都很大。悬链面的面积第二变分已经表明，这些相互抵消的曲率并不会从稳定性问题中消失。若环境本身有固定曲率，还能对第二基本形式再求一次 Laplace，得到一个控制其大小与空间变化的非线性方程。这一次，交换两次协变导数所产生的内在曲率成为关键。

## 70.1 极小性怎样消去一个散度

设 $(M^m,g)$ 是常截面曲率 $\kappa$ 的 Riemann 环境 $X^{m+1}$ 中的光滑双侧等距浸入超曲面，$m\ge2$，取全局单位法向 $n$。先不要求紧性。记 $A$ 为标量第二基本形式，$A^\sharp$ 为相应形算子，即
$$
 A(X,Y)=g(A^\sharp X,Y),\qquad
 \overline\nabla_X n=-dF(A^\sharp X).
$$
采用第十章曲率号，写 $R^M$ 为 $M$ 的内在曲率。假设浸入极小，即 $\operatorname{tr}_g A=0$。常曲率环境的 Codazzi 方程（第三十八章）给
$$
 (\nabla_X A)(Y,Z)=(\nabla_Y A)(X,Z).
 \tag{70.1}
$$
由于 $A$ 本身对称，其一阶协变导数对三个指标全对称。取正交规范移动标架并对其中两项缩并，
$$
 \sum_k(\nabla_{e_k} A)(e_k,e_j)
     =\nabla_{e_j}(\operatorname{tr}_g A)=0 .
$$
换言之，$A$ 的散度为零。这里用到了极小性，并非所有仍有变动平均曲率的超曲面都有此结论。

## 70.2 交换导数，出现内在截面曲率

对 $A$ 取粗 Laplace（号与普通函数 Laplace 相同）
$$
 \Delta A=\sum_k\bigl(\nabla_{e_k}\nabla_{e_k}A
                          -\nabla_{\nabla_{e_k}e_k}A\bigr).
$$
在任一点，取该点联络系数为零的正交规范标架，并在该点对角化 $A_{ij}=\lambda_i\delta_{ij}$。用 $\nabla_k$ 简记 $\nabla_{e_k}$，二阶导数按张量的协变导数理解。Codazzi 与前一节的散度等式依次给
$$
 \begin{aligned}
 (\Delta A)_{ij}
   &=\sum_k\nabla_k\nabla_k A_{ij}
    =\sum_k\nabla_k\nabla_i A_{kj}\\
   &=\sum_k(\nabla_k\nabla_i-\nabla_i\nabla_k)A_{kj}.
 \end{aligned}
$$
在此标架里，交换两次导数的曲率作用为
$$
 (\Delta A)_{ij}
   =\sum_k\bigl[
      -A(R^M(e_k,e_i)e_k,e_j)-A(e_k,R^M(e_k,e_i)e_j)
     \bigr].
$$
这是第十章曲率交换式在二阶协变张量上的形式：对 $A(Y,Z)$ 作交换，普通函数项的曲率作用为零，而两个输入向量各接受一次正的曲率作用，把它们移到张量侧便得到两个负号。

在承载主方向的正交标架中，Gauss 方程给 $K_{ki}=\kappa+\lambda_k\lambda_i$（$k\ne i$），并且
$$
 R^M(e_k,e_i)e_j=K_{ki}(\delta_{ij}e_k-\delta_{kj}e_i).
$$
若 $j\ne i$，上式的非零成分与对角的 $A$ 配对后都消失，故 $(\Delta A)_{ij}=0$。若 $j=i$，第一项给 $K_{ki}\lambda_i$，第二项给 $-K_{ki}\lambda_k$。设 $S=|A|^2=\sum_i\lambda_i^2$，利用 $\sum_i\lambda_i=0$ 求和，
$$
 \begin{aligned}
 (\Delta A)_{ii}
 &=\sum_{k\ne i}(\kappa+\lambda_k\lambda_i)(\lambda_i-\lambda_k)\\
 &= (m\kappa-S)\lambda_i .
 \end{aligned}
$$
求和可补上 $k=i$ 的零项。于是得到不依赖主标架的张量恒等式
$$
 \boxed{\Delta A=(m\kappa-|A|^2)A.}
 \tag{70.2}
$$
它不要求主曲率在空间中为常数；对角化只在每个计算点使用。

## 70.3 Simons 恒等式及其尺度

对平方范数 $S=|A|^2$ 用度量相容性作乘积求导，再代入 (70.2)，得

$$
 \boxed{\frac12\Delta S=|\nabla A|^2+m\kappa S-S^2.}
 \tag{70.3}
$$

这是极小超曲面中的 Simons 恒等式。在闭连通浸入上积分没有边界项，因此
$$
 \int_M|\nabla A|^2\,dV_g
      =\int_M S(S-m\kappa)\,dV_g .
 \tag{70.4}
$$
当环境是球面 $\kappa>0$ 时，空间中的弯曲大小与其变化率受到同一个阈值控制。如果每一点的曲率平方都低于 $m\kappa$，右边不能靠不同位置的正贡献补偿；下一章将把这一点推进为几何分类。

先检验两个例子。球面内的赤道大球是全测地超曲面，$S=0$、$\nabla A=0$，恒等式两边皆零。对半径 $R$ 球面内的极小乘积 $S^p(r)\times S^q(s)$，$p+q=m$，第六十四章给 $r^2=pR^2/m$、$s^2=qR^2/m$。两个主曲率的平方分别为 $s^2/(r^2R^2)=q/(pR^2)$ 及 $r^2/(s^2R^2)=p/(qR^2)$，所以 $S=m/R^2=m\kappa$。两个方向的积联络都保持各自分布，主曲率又为常数，故 $\nabla A=0$。这也是等式两边同为零的例子。

## 习题

<div data-mb-exercise="ch70-ex01">

**练习 70.1。** 不先假定极小性，从 Codazzi 推出 $\operatorname{div}A=\nabla(\operatorname{tr}_g A)$（把一形式和向量用度量识别）。对闭流形的任意光滑二阶协变张量 $B$，证明 $\int\langle\Delta B,B\rangle=-\int|\nabla B|^2$，并据 (70.2) 再核对 (70.4)。

</div>

<div data-mb-exercise="ch70-ex02">

**练习 70.2。** 将球面环境及其中的极小超曲面整体缩放长度 $s>0$。分别计算 $\kappa,S,|\nabla A|^2$ 以及 $\Delta S$ 的倍率，验证 (70.3) 的各项具有同一尺度。

</div>

<div data-mb-exercise="ch70-ex03">

**练习 70.3。** 对任意满足 $r^2+s^2=R^2$ 的球面乘积 $S^p(r)\times S^q(s)$，构造单位法向，直接求两个主曲率及极小条件；在极小时核对 $S=m\kappa$。

</div>

<div data-mb-exercise="ch70-ex04">

**练习 70.4。** 设 $M$ 为闭极小球面超曲面且 $S$ 不恒零。由 (70.4) 推出 $\max_M S\ge m\kappa$ 及 $\int|\nabla A|^2\le(\max_M S-m\kappa)\int S$。若 $S$ 恒为正常数 $s_0$，再求 $|\nabla A|^2$。

</div>

<div data-mb-exercise="ch70-ex05">

**练习 70.5。** 令 $f_\epsilon=(S+\epsilon^2)^{1/2}$，$\epsilon>0$。由 $|\nabla S|^2\le4S|\nabla A|^2$ 与 (70.3) 证明 $\Delta f_\epsilon\ge(m\kappa-S)S/f_\epsilon$，并在 $S>0$ 的开集上导出关于 $\sqrt S$ 的对应不等式。为什么这里先加 $\epsilon$？

</div>

[查看本章题解](SOLUTIONS.md#第七十章)
