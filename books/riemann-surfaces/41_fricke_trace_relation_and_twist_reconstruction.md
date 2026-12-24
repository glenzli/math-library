# 第四十一章　三条闭测地线的迹为什么满足一个三次方程，怎样反解扭转量

上一章用两个双曲平移直接计算带一洞环面的穿缝长度。只测原缝线和穿缝线的长度，还不能区分正、负扭转；如果再测在穿缝线上添加一圈缝线后的长度，就能读到扭转的方向。本章将这三份长度分别写成矩阵迹，证明它们满足 Fricke 三次关系，并建立一个可核对的精确反演。

## 41.1 两个行列式一矩阵的迹恒等式

令 $A,B\in\mathrm{SL}_2(\mathbb C)$，只定义

$$
x=\operatorname{tr}A,\qquad y=\operatorname{tr}B,\qquad
z=\operatorname{tr}(AB).
$$

由于 Cayley–Hamilton 恒等式 $A^2-xA+I=0$，有 $A^{-1}=xI-A$；同理 $B^{-1}=yI-B$。展开交换子的迹：

$$
\begin{aligned}
\operatorname{tr}(ABA^{-1}B^{-1})
={}&xy z-x\operatorname{tr}(AB^2)
-y\operatorname{tr}(A^2B)+\operatorname{tr}((AB)^2).
\end{aligned}
$$

用同一恒等式，$\operatorname{tr}(AB^2)=yz-x$、$\operatorname{tr}(A^2B)=xz-y$，而 $\operatorname{tr}((AB)^2)=z^2-2$（因为 $AB$ 仍为行列式一）。于是得到称为 Fricke 的恒等式

$$
\boxed{
\operatorname{tr}[A,B]=x^2+y^2+z^2-xyz-2.
}
\tag{41.1}
$$

它对任何上述复矩阵成立，不要求矩阵来自双曲离散群。因此仅检查 (41.1) 不能证明任意迹三元组来自一张给定类型的双曲曲面；几何实现还需要额外的正性和构造条件。

## 41.2 一洞双曲环面的三条标记曲线

现在取[上一章](40_one_holed_torus_twist_and_crossing_length.md)所构造边界长 $b>0$、缝线长 $\ell>0$、实扭转 $s$ 的环面及矩阵 $A=A_\ell,B=B_s=B_0A_s$。记

$$
a=\ell/2,\quad t=s/2,\quad
C=\sqrt{1+\frac{\cosh^2(b/4)}{\sinh^2 a}}.
$$

定义正迹（各矩阵提升按上一章选择）

$$
\boxed{
x=2\cosh a,\qquad
y=2C\cosh t,\qquad
z=2C\cosh(t+a).
}
\tag{41.2}
$$

最后一式由迹循环 $\operatorname{tr}(AB_0A_s)=\operatorname{tr}(B_0A_s A)$，且 $A_sA=A_{s+\ell}$。三元组分别是缝线、穿缝线及添加一整圈缝线后的穿缝类的正迹。三者严格大于二。

利用 $\cosh(t+a)=\cosh a\cosh t+\sinh a\sinh t$，可算

$$
\begin{aligned}
y^2+z^2-xyz
&=(z-\cosh a\,y)^2-\sinh^2a\,y^2\\
&=4C^2\sinh^2a(\sinh^2t-\cosh^2t)
=-4C^2\sinh^2a.
\end{aligned}
$$

故 $x^2+y^2+z^2-xyz=4(\cosh^2a-C^2\sinh^2a)=-4\sinh^2(b/4)$。即

$$
\boxed{
x^2+y^2+z^2-xyz=2-2\cosh(b/2).
}
\tag{41.3}
$$

对一洞环面，边界环路对应基本群的交换子（方向相反的约定也只取逆）；由 (41.1) 其实际迹为 $-2\cosh(b/2)$，绝对值的确表示长 $b$ 的双曲型元素。这同时核对了由裤子长度得到的 $C$ 与矩阵构造。若形式上令 $b\downarrow0$，(41.3) 变为 $x^2+y^2+z^2=xyz$；这是尖点极限的 Markoff 型关系，但这里不另行证明退化几何的全部极限性质。

## 41.3 从三个迹恢复带标记参数

固定 $b>0$，从 $x,y,z$ 可恢复

$$
a=\operatorname{arcosh}(x/2),\qquad
C=\sqrt{1+\cosh^2(b/4)/\sinh^2 a}.
$$

然后由 (41.2) 有

$$
\cosh t=\frac{y}{2C},\qquad
\sinh t=\frac{z-(x/2)y}{2C\sinh a}.
$$

所以

$$
\boxed{
\ell=2\operatorname{arcosh}(x/2),\qquad
s=2\operatorname{arsinh}
\left(\frac{z-(x/2)y}{2C\sinh a}\right).
}
\tag{41.4}
$$

若只给 $x,y$，最多知道 $|\sinh t|$（非零扭转不能区分正负）；添上 $z$ 则可恢复有符号的 $s$。

还可以反过来检验一组三个正迹是否落在这个构造族。设实数 $x,y,z>2$ 满足 (41.3)，用 $x,b$ 定义上述 $a,C$，再令

$$
u=\frac{y}{2C},\qquad
v=\frac{z-(x/2)y}{2C\sinh a}.
$$

将 (41.3) 改写成平方差，立即给 $u^2-v^2=1$；因 $u>0$，存在唯一实数 $t$ 使 $u=\cosh t,v=\sinh t$（取 $t=\operatorname{arsinh}v$）。因此这组迹由 $\ell=2a>0,s=2t$ 的上述裤子粘合构造精确实现。本节在这一族的固定缝线、接缝标记之内提供完备的迹与参数双向公式，不需要在这里证明任意带标记双曲曲面都拥有某个预先指定的裤子分解。

若连 $b$ 也不预先给定，而知道三迹来自这一族，则由 (41.3)

$$
b=2\operatorname{arcosh}
\left(1-\frac{x^2+y^2+z^2-xyz}{2}\right)
$$

也能同时恢复。

## 41.4 一次整圈扭转在三次曲面上的代数作用

当 $s$ 增加 $\ell$，有 $B_{s+\ell}=B_s A$。记新三迹为 $(x',y',z')$，于是

$$
x'=x,\quad y'=z,\quad
z'=\operatorname{tr}(AB_s A)
=\operatorname{tr}(B_s A^2)=xz-y.
$$

因此整圈扭转在迹上成为多项式变换

$$
\boxed{(x,y,z)\longmapsto(x,z,xz-y).}
\tag{41.5}
$$

将其代入三次式可直接检查保持 $x^2+y^2+z^2-xyz$。当 $s$ 减少 $\ell$，反变换为 $(x,y,z)\mapsto(x,xy-z,y)$。这与同一未标记粘合度量在整圈扭转下不变相符，而不同标记改变了被测量的两条穿缝类。

对固定 $x>2$，若只知道 $y$，则 $z$ 满足

$$
z^2-xyz+\left(x^2+y^2+4\sinh^2(b/4)\right)=0.
$$

两根对应 $t$ 与 $-t$，只有零扭转时重合。这说明三次迹关系并不是丢弃了几何的方向信息，而是在缺少一个坐标时给出真实的双值选择；三条长度一旦给齐，(41.4) 即可将该选择消除。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 不使用双曲几何，逐步通过 Cayley–Hamilton 推导 (41.1)，并说明即使矩阵迹都已实数，也不能仅凭该恒等式断言矩阵所属群是离散的。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 判断迹三元组 $(x,y,z)=(3,4,4)$ 是否属于某个正边界长的上述一洞环面构造族，求其 $b,\ell,s$（用反双曲函数表示）。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 固定 $b>0$、$x>2$，证明上述构造族中 $y\ge2C$。若 $y>2C$，求两个可能的 $z$ 值，并证明它们分别对应 $t$、$-t$，说明哪一个值较大。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 从 (41.5) 出发，直接计算反变换并证明它们保持三次式。若令 $y_0=y,y_1=z$，连续施加正向整圈扭转给出的 $y_k$ 满足什么递推？

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 假设 $x,y,z>2$ 且满足 (41.3)（$b>0$）。不直接假定它们已是三条真实长度，验证 $u,v$ 的平方差恒等式，然后证明确有上面裤子自粘的一洞环面实现此三元组。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
