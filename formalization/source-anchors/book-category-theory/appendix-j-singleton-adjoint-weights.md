# #h-f19d23cf3b1d7e7b 伴随距离模的零点表示

习题 #h-363cc73c86e6ef44（由两个零权恢复距离）：设有伴随的距离模 $\varphi:1\nrightarrow X$ 与 $\psi:X\nrightarrow1$，且在某个 $x$ 上 $\varphi(x)=\psi(x)=0$。证明 $\varphi(y)=d_X(x,y)$、$\psi(y)=d_X(y,x)$。若有两个这样的点，它们之间应满足什么条件？

解答 #h-f3031848b60d4db7（对应 @h-363cc73c86e6ef44）：按通常数值序写出余单位。因为合成的中间集合是单点，对任意 $a,b\in X$ 有 $d_X(a,b)\le\psi(a)+\varphi(b)$。靶端传播与该不等式给出
$$
 \varphi(y)\le\varphi(x)+d_X(x,y)=d_X(x,y)
 \le\psi(x)+\varphi(y)=\varphi(y).
$$
源端传播与余单位给出
$$
 \psi(y)\le d_X(y,x)+\psi(x)=d_X(y,x)
 \le\psi(y)+\varphi(x)=\psi(y).
$$
于是两条表示公式成立。第二个点的两个权都为零恰当且仅当它同 $x$ 之间的两个有向距离都为零。所有距离和两个权恒为零的两点空间给出了两个不同零点的例子。
