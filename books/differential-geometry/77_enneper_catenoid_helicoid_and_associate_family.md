# 第七十七章　悬链面和螺旋面为什么有相同的局部尺子，却不是同一张曲面

Weierstrass 表示允许直接改变全纯微分，而不先猜测空间中的曲面形状。最特别的一种改变，甚至不需要换亚纯函数，只给每个分量乘上同一个单位复数。这样既不会改变空向量关系，也不会改变诱导度量。但原来没有实部的周期可能转出实部，使闭合的圆筒变成沿竖直方向不断伸展的螺旋面。这正好把局部等距与整体闭合的区别画出来。

## 77.1 Enneper 曲面：度量正则不保证嵌入

取 $M=\mathbb C$，$g=z$、$\eta=2\,dz$。由 (76.4)，
$$
 \boldsymbol\phi=(1-z^2,\ i(1+z^2),\ 2z)\,dz ,
$$
它有整个平面的全纯原函数。以原点为基点取积分实部，得
$$
 F(x,y)=\left(x-\tfrac13 x^3+xy^2,\
             -y-x^2y+\tfrac13 y^3,\
             x^2-y^2\right).
 \tag{77.1}
$$
由 (76.5)、(76.7)，
$$
 ds^2=(1+|z|^2)^2|dz|^2,\qquad
 K=-\frac4{(1+|z|^2)^4}.
$$
度量处处正且大于等于 Euclidean 度量，所以完备：诱导距离下的 Cauchy 列也是 Euclidean Cauchy 列；在所收敛点的小邻域内，两度量有统一的上下界，遂在诱导距离下收敛。由径向积分，
$$
 \int_{\mathbb C}K\,dA=-8\pi\int_0^\infty\frac{r\,dr}{(1+r^2)^2}
                      =-4\pi .
$$
尽管定义域无分歧、度量也完备，$F$ 却并非单射：代 $y=0,x=\pm\sqrt3$，两点都映到 $(0,0,3)$。这便是 Enneper 曲面的一种参数化，它表明全纯数据的局部非退化并没有自动编码全局自交的排除条件。

## 77.2 一对共轭的完整参数式

改取定义域 $\mathbb C$，$g=e^z,\ \eta=e^{-z}dz$（此处 $z=s+i\theta$，两个参数都为实数）。空向量一形式为
$$
 \boldsymbol\phi=(-\sinh z,\ i\cosh z,\ 1)\,dz ,
 \qquad \int\boldsymbol\phi=(-\cosh z,\ i\sinh z,\ z).
$$
当然这里原函数只确定到常向量。取实部给
$$
 C(s,\theta)=(-\cosh s\cos\theta,-\cosh s\sin\theta,s).
 \tag{77.2}
$$
它是悬链面的参数式，与标准悬链面只差绕竖轴旋转 $\pi$；因为 $C$ 在 $\theta\mapsto\theta+2\pi$ 下保持不变，可以下降到圆筒 $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$。

若将同一份 $\boldsymbol\phi$ 乘 $i$，取新原函数的实部，得到
$$
 H(s,\theta)=(\sinh s\sin\theta,-\sinh s\cos\theta,-\theta).
 \tag{77.3}
$$
这是一张螺旋面：固定 $\theta$，$s$ 改变时，水平有向半径 $\sinh s$ 从负无穷到正无穷，整条形象是固定高度的一条直线；随 $\theta$ 改变，直线方向转动，且高度均匀改变。第三个坐标给定 $\theta$，再由水平向量沿 $(\sin\theta,-\cos\theta)$ 的投影恢复 $\sinh s$，所以 $H$ 单射。$|H|^2=\sinh^2s+\theta^2$ 还说明它适当，故整个螺旋面是嵌入。它却不能下降到上述圆筒，因为 $\theta$ 增加 $2\pi$ 会让第三坐标改变 $-2\pi$。

从 (76.5)，两者在共同的覆盖平面上的诱导度量都是
$$
 ds^2_{\rm ind}=\cosh^2s\,(ds^2+d\theta^2),\qquad
 K=-\operatorname{sech}^4s .
 \tag{77.4}
$$
前者适合在圆筒定义域上理解，后者适合在平面定义域上理解。诱导度量都大于等于相应的完备平坦度量，故完备。然而悬链面的总曲率为 $-4\pi$（角度只积分一圈，$s$ 全实轴积分），螺旋面的总负曲率积分则因 $\theta$ 方向无界而发散到 $-\infty$。局部曲率函数相同，却不意味着整个曲面的曲率积分相同。

## 77.3 周期如何限制伴随族

更一般地，从同一个全纯原函数 $P=\int\boldsymbol\phi$ 取
$$
 F_\alpha=\operatorname{Re}(e^{i\alpha}P)=\cos\alpha\,C+\sin\alpha\,H
 \qquad(\alpha\in\mathbb R).
 \tag{77.5}
$$
它仍是极小浸入，且度量由 (76.5) 完全不变：$\boldsymbol\phi$ 的每个分量乘同一个模为一的复数，空向量关系与 Hermitian 平方范数都不变。这样在覆盖平面上得到一个伴随族。

要判定哪一个成员真正定义在圆筒上，只需检查该圆筒的生成闭路。$P(z+2\pi i)-P(z)=(0,0,2\pi i)$，所以
$$
 F_\alpha(s,\theta+2\pi)-F_\alpha(s,\theta)
                   =(0,0,-2\pi\sin\alpha).
$$
因此当且仅当 $\alpha$ 为 $\pi$ 的整数倍时，可下降到同一个圆筒定义域。特别地，给悬链面的全纯微分乘 $i$ 后，局部等距仍保留，全局闭合却被破坏了。周期条件是几何数据的一部分，不能只从第一、第二基本形式的局部比较中省掉。

## 习题

<div data-mb-exercise="ch77-ex01">

**练习 77.1。** 在 Enneper 参数化 (77.1) 中沿 $x=0$ 寻找另一对相交点。用 (76.6) 计算这一对点的单位法向，说明两个局部图像虽然位置相同，但切平面不同。

</div>

<div data-mb-exercise="ch77-ex02">

**练习 77.2。** 对螺旋面 (77.3)，在固定有向半径 $r=\sinh s$ 时计算参数 $\theta$ 增加 $2\pi$ 的竖直位移、水平位移，并写出以 $r,\theta$ 为坐标的度量。

</div>

<div data-mb-exercise="ch77-ex03">

**练习 77.3。** 对 (77.5)，若希望定义域能够改成角周期 $2k\pi$ 的圆筒，其中 $k\ge1$ 为整数，证明这并不能给出更多允许的相位 $\alpha$。说明全平面上不同相位初始切向量怎样改变。

</div>

<div data-mb-exercise="ch77-ex04">

**练习 77.4。** 对螺旋面 (77.3)，在参数带 $\{s\in\mathbb R,-L\le\theta\le L\}$ 上计算总 Gauss 曲率，$L>0$。与一圈标准悬链面的数值比较。

</div>

<div data-mb-exercise="ch77-ex05">

**练习 77.5。** 不直接使用 (76.4) 的 $\eta$ 与 $g$，从螺旋面参数式自身的 $H_s-iH_\theta$ 重新求向量值全纯一形式，恢复其 Weierstrass 数据，并核对它和悬链面的共轭关系。

</div>

[查看本章题解](SOLUTIONS.md#第七十七章)
