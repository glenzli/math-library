# Approximation Theory — Ch.79.3 exact shared random-shift mean-square error

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L53–60, anchor h-86b8b5cbb7dbc63e.

真实 Haar 均匀单共享随机平移格点规则无偏，精确均方误差等于非零对偶频率上的 Fourier 系数平方和，节点一般相关。 固定真实连续 Fourier 输入 f，原生乘积 Haar 概率测度 lMeasure d 表示一个共享平移；将已严格验收的实际格点误差逐点等于非零对偶掩码的真实连续 Fourier 级数，掩码保持原加权平方可和，零频率严格为0。用原生真实积分与 Fourier 零系数得误差均值0和规则无偏；将该级数嵌入真实 L² 后调用 Mathlib 多维 Fourier Parseval，验证真实积分与非零对偶实际系数平方和相等。共同平移导致两节点位置的差值完全由离散索引决定；在任一真实非零对偶模式上，各节点采样同为该均匀相移模式，二者均值0、复协方差恰为1，确证非独立现象。无代理。
