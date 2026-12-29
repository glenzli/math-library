# #h-875d0dff39f36240 椭圆投影宽与周长的积分

习题 #h-1fdb7599aab5112d（椭圆投影宽与周长的积分）：对半轴 $a,b>0$ 的轴对齐椭圆，证明宽度是 $2\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$。由推论 13.3 写出周长积分，再与通常的椭圆参数速度积分核对两者相等。

解答 #h-5839fdad465e4853（对应 @h-1fdb7599aab5112d）：椭圆边界写作 $(a\cos s,b\sin s)$，投影为 $a\cos\theta\cos s+b\sin\theta\sin s$。这是振幅 $\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$ 的单个正弦波，最大、最小为振幅的正负，故宽度为两倍振幅。推论 13.3 给
$$
P=2\int_0^\pi\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}\,d\theta.
$$
常规速度积分为 $\int_0^{2\pi}\sqrt{a^2\sin^2 s+b^2\cos^2 s}\,ds$。被积函数以 $\pi$ 为周期，平移 $s$ 一个 $\pi/2$ 交换两个平方三角函数，正化成以上表达式。圆的情形 $a=b$ 则立即得到 $2\pi a$。
